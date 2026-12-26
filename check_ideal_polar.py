"""Exhaustive checks of the tree examples in IDEAL_POLAR.md."""
from itertools import product


def example(h, connected):
    m = (1 << h)-1
    # x[i], y[i], b[i], z[i] laid out in that order, zero-based.
    vec = [1 << i for i in range(m)] * (3 if connected else 2)
    if connected:
        vec.extend(3 << i for i in range(m-1))
    pre = [0]*len(vec)
    def edge(i,j):
        pre[j] |= 1 << i
    def visit(l,r):
        if l == r:
            return
        i = (l+r)//2
        for j in range(l,i):
            edge(j, m+i)
            edge(m+j, m+i)
        for j in range(i+1,r):
            edge(m+i, j)
            edge(m+i, m+j)
        visit(l,i)
        visit(i+1,r)
    visit(0,m)
    if connected:
        for i in range(m):
            if i >= 2:
                edge(m+i-2, 2*m+i)
            if i+1 < m:
                edge(2*m+i, m+i+1)
        for i in range(m-1):
            if i:
                edge(m+i-1, 3*m+i)
            if i+2 < m:
                edge(3*m+i, m+i+2)
    return m,vec,pre


def rank(vec,mask):
    piv = {}
    while mask:
        v = vec[(mask & -mask).bit_length()-1]
        mask &= mask-1
        while v:
            p = v.bit_length()
            if p not in piv:
                piv[p] = v
                break
            v ^= piv[p]
    return len(piv)


def check(h, connected):
    m,vec,pre = example(h,connected)
    rankmap, todo = {}, [0]
    adj = [set() for _ in vec]
    while todo:
        s = todo.pop()
        if s in rankmap:
            continue
        r = rankmap[s] = rank(vec,s)
        live = []
        for i,t in enumerate(pre):
            if s >> i & 1 or t & ~s:
                continue
            v = s | 1 << i
            todo.append(v)
            if rank(vec,v) == r:
                continue
            for j in live:
                if rank(vec,v | 1 << j) == r+1:
                    adj[i].add(j)
                    adj[j].add(i)
            live.append(i)
    defect = max(a+b-rankmap[s&t]-rankmap[s|t]
                 for s,a in rankmap.items() for t,b in rankmap.items())
    assert 1 <= defect <= (5 if connected else 1)
    if connected:
        comp = {0}
        for _ in vec:
            comp |= set().union(*(adj[i] for i in comp))
        assert len(comp) == len(vec)
    tests = []
    for path in product((0,1),repeat=h):
        l,r,s = 0,m,0
        for bit in path:
            i = (l+r)//2
            if bit:
                for j in range(l,i):
                    s |= 1 << j | 1 << (m+j)
                s |= 1 << (m+i)
                l = i+1
            else:
                s |= 1 << i
                r = i
        if connected:
            for j in range(2*m,len(vec)):
                if any(s >> t & 1 and pre[t] >> j & 1 for t in range(m,2*m)):
                    s |= 1 << j
        assert s in rankmap
        assert rankmap[s] == rank(vec,s & ((1 << (2*m))-1))
        tests.append(s)
    # Optimise the total hit count by greedy in decreasing frequency.
    basis = 0
    for i in sorted(range(len(vec)), key=lambda i: -sum(s >> i & 1 for s in tests)):
        if rank(vec,basis | 1 << i) > basis.bit_count():
            basis |= 1 << i
    loss = sum(rankmap[s]-(s & basis).bit_count() for s in tests)
    assert loss*2 == h*len(tests)
    print(h, connected, len(vec), len(rankmap), defect, loss/len(tests))


if __name__ == '__main__':
    print('height connected labels ideals max-defect mean-deficit')
    for h in range(1,5):
        for flag in (False,True):
            check(h,flag)
