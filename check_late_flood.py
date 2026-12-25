"""Exact-rational checks of the adaptive erasure argument on the multi-star family."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import log2
from check_ambiguous_flood import walk, close


def split(law, y, cap):
    # Greedy contiguous bins from the current conditional law.
    groups = []
    total = sum(law.values())
    for j in range(H):
        w = sum(p for x,p in law.items() if x[y] == j)
        if not groups or groups[-1][1]+w > cap*total:
            groups.append([[],0])
        groups[-1][0].append(j)
        groups[-1][1] += w
    return [g[0] for g in groups]


def setup():
    cap = H+1
    B = set(range(H*(cap+N)))
    Y = list(range(len(B),len(B)+N))
    roots = list(range(len(B)+N,len(B)+N+H))
    edges = {(r*H+x,y) for r,y in enumerate(Y) for x in range(H)}
    edges |= {(r*H+x,t) for x,t in enumerate(roots) for r in range(N)}
    edges |= {(N*H+i*cap+j,t) for i,t in enumerate(roots) for j in range(cap)}
    return B, Y, roots, edges


def test(hide):
    B,Y,roots,edges = setup()
    law = {x:1+12*(x[0] == x[2])+9*(x[1] == x[2]) for x in product(range(H),repeat=N)}
    total = sum(law.values())
    # The helper event is equality of slots in this family. All tests up to
    # admission at j give precisely the inequalities j-1 <= slot < j.
    index = defaultdict(int)
    messages = defaultdict(int)
    coded = {}
    obs = []
    for x,w in law.items():
        order = sorted(B)
        for i,t in enumerate(roots):
            order.extend(y for y,v in zip(Y,x) if v == i)
            order.append(t)
        blocks, actual = close(B,edges,order,H+1)
        assert actual == roots
        past = law
        replies, survivor = [], []
        for y in range(N):
            bins = split(past,y,F(1,2) if y < N-1 else F(0))
            group = next(g for g in bins if x[y] in g)
            # The own test or last crossing identifies a nonsingleton bin.
            if len(group)>1:
                target = x[y]+1 if x[y]<group[-1] else x[y]
                assert next(g for g in bins if target in g and target-1 in g)==group
                survivor.append(y)
            replies.append(tuple(group))
            past = {z:p for z,p in past.items() if z[y] in group}
        helpers = tuple(y for y in range(N) if y not in survivor and
                        min(x[y],H-1-x[y])>=1 and not hide(x,y))
        answer = tuple((y,x[y]) for y in helpers)
        msg = (tuple(survivor),tuple(None if y in helpers else x[y] for y in range(N)))
        messages[msg] += w
        tokens = {Y[y]:j+1 for y,j in enumerate(msg[1]) if j is not None}
        slots = {t:(j,j) for j,t in enumerate(roots)} | {y:(0,H) for y in Y}
        for y,j in answer:
            slots[Y[y]]=(j,j)
        assert walk(B,set(Y+roots),edges,list(zip(roots,range(1,H+1))),slots,{},tokens)[0]==blocks
        for mask in product([False,True],repeat=N):
            event = tuple((y,x[y]) for y,b in enumerate(mask) if b)
            for i in range(N+1):
                index[event,tuple(replies[:i])] += w
        obs.append((msg,answer,tuple(replies),w))
    surprise = info = lifts = 0
    for msg,answer,replies,w in obs:
        kept = F(index[answer,()],total)
        forced = F(1)
        for i in range(N):
            def conditional(event):
                return F(index[event,replies[:i+1]],index[event,replies[:i]])
            later = tuple((y,j) for y,j in answer if y>i)
            r = conditional(answer)
            if i in msg[0]:
                assert r == conditional(later)
                forced *= r
                lifts += (r > conditional(()))
            else:
                kept *= r
        key = msg,answer,replies
        coded[key] = F(messages[msg],total)*kept
        assert F(w,total) <= kept*forced
        surprise -= w*log2(forced)/total
        info -= w*log2(messages[msg]/total)/total
    assert sum(coded.values()) <= 1 and surprise <= info+1e-10
    return len(obs), lifts, round(surprise,3),round(info,3)


if __name__ == '__main__':
    H,N = 6,3
    for hide in (lambda x,y:False, lambda x,y:x[0]%2==0, lambda x,y:True):
        print('orders, lifts, surprise, message entropy:',test(hide))
