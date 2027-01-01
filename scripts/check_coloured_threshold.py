"""Simulate recursive coloured thresholds. Prices stand for distinct labels.
Explicit comparisons replace the sparse cell reporter in this test only.
"""
from collections import Counter
from itertools import product, permutations
from random import Random


def truth(rows):
    return {(t,c) for t,c,p,xs in rows if p < t and all(x < t for x in xs)}


def report(rows, k, n, rng, stats):
    if not rows:
        return set()
    if k == 0:
        # All tags sorted. Search the per-colour minima by exponential search.
        return {(t,c) for t,c,p,_ in rows if p < t}
    L = max(2,n.bit_length())
    keys = {x[0] for _,_,_,x in rows}
    sample = {x for x in keys if rng.randrange(L) == 0}
    sub = {(t,c,max(p,x[0]),x[1:]) for t,c,p,x in rows if x[0] in sample}
    found = report(sub,k-1,n,rng,stats)
    rest = {r for r in rows if r[:2] not in found}

    # Ignore colours and report all participating first-coordinate keys.
    parts = {(t,x[0],p,x[1:]) for t,c,p,x in rest}
    active = participants(parts,k-1,n,rng,stats)
    assert all(x not in sample for _,x in active)
    sub = {(t,c,p,x[1:]) for t,c,p,x in rest if (t,x[0]) in active}
    ans = found | report(sub,k-1,n,rng,stats)
    assert ans == truth(rows)
    stats['calls'] += 1
    return ans


def participants(parts,k,n,rng,stats):
    if not parts:
        return set()
    expected = {(t,x) for t,x,p,ys in parts if x<t and p<t and all(y<t for y in ys)}
    den = max(2,n.bit_length())
    while True:
        pilot = sorted({t for t,_,_,_ in parts},reverse=True)
        pilot = [t for t in pilot if rng.randrange(den) == 0]
        blocked = set()
        known = set()
        tags = {}
        for t in pilot:
            for u,x,p,ys in parts:
                if t != u or x in tags or (t,x) in known:
                    continue
                tail = (p,)+ys
                if not blocked.isdisjoint(tail):
                    continue
                fail = next((a for a in tail if a>=t),None)
                if fail is not None:
                    blocked.add(fail)
                elif x<t:
                    known.add((t,x))
                else:
                    tags[x] = t
                if len(known)>n:
                    break
            if len(known)>n:
                break
        if len(known)<=n:
            break
        stats['retries'] += 1
        den *= 2
    assert all(p<=x for x,p in tags.items())
    assert known == {(t,x) for t,x in expected if t in pilot}
    sub = {(t,x,max(p,tags.get(x,-1)),ys) for t,x,p,ys in parts if t not in pilot}
    candidates = report(sub,k,n,rng,stats)
    ans = known | {(t,x) for t,x in candidates if x<t}
    assert ans == expected
    stats['passes'] += 1
    return ans


if __name__ == '__main__':
    rng = Random(917)
    stats = Counter()
    for order in permutations(range(5)):
        a,b,c,t,u = order
        for mask in range(256):
            rows = {(z,i,-1,edge) for j,(z,i,edge) in enumerate(
                product((t,u),range(2),((a,b),(c,a)))) if mask >> j & 1}
            report(rows,2,5,rng,stats)
            stats['instances'] += 1
    for k in range(1,6):
        n = 24
        for _ in range(100):
            rows = {(rng.randrange(n),rng.randrange(6),rng.randrange(-1,n),
                     tuple(rng.randrange(n) for _ in range(k))) for _ in range(150)}
            report(rows,k,n,rng,stats)
            stats['instances'] += 1
    # Dense first-coordinate memberships force the capped pilot to retry.
    n = 128
    participants({(t,x,-1,()) for t in range(64,n) for x in range(64)},0,n,rng,stats)
    assert stats['retries']
    print(stats)
