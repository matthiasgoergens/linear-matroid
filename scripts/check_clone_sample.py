"""Check clone sampling by direct enumeration of the two-copy constraints."""
from itertools import product
from collections import Counter
from check_span_forecast import matroids


def check(rank, n, d, k, stats):
    # Relabel so the hidden order is increasing.
    g = [rank[(2 << i)-1]-rank[(1 << i)-1] for i in range(n)]
    signs = [2*x-1 for x in g]
    subsets = [[i for i in range(n) if u >> i & 1] for u in range(1 << n)]
    cap = [(d-k)*len(a)//2 + k*r for a, r in zip(subsets, rank)]
    slack = [k*(2*r-len(a)) for a,r in zip(subsets,rank)]
    # Feasible totals on all physical labels (frozen and released).
    # A block has d distinct interchangeable labels, two copies apiece.
    totals = [v for v in product(range(d-k,d+k+1), repeat=n)
              if sum(v) == d*n and all(sum(v[i] for i in a) <= 2*c
                                      for a,c in zip(subsets,cap))]
    for s in product(range(d+1), repeat=n):
        c = max(v for v in totals if all(abs(x-d) <= m for x,m in zip(v,s)))
        y = [x-d for x in c]
        profile = [min(h+sum(m for i,m in enumerate(s) if (a^u) >> i & 1)
                       for u,h in enumerate(slack)) for a in range(1 << n)]
        assert y == [profile[(2 << i)-1]-profile[(1 << i)-1] for i in range(n)]
        delta = sum(abs(x-k*z) for x,z in zip(y,signs))
        assert delta <= 2*sum(max(0,k-m) for m in s)
        errors = sum(m-x*z for x,z,m in zip(y,signs,s))
        assert errors <= sum(abs(k-m) for m in s)
        # Ordinary restriction, evaluated independently via prefix ranks.
        prefix = [min(k*rank[u]+sum(s[i] for i in range(j) if not u >> i & 1)
                      for u in range(1 << n)) for j in range(n+1)]
        z = [b-a for a,b in zip(prefix,prefix[1:])]
        assert sum(abs(x-k*w) for x,w in zip(z,g)) <= 2*sum(
            max(0,k-m) for m,w in zip(s,g) if w)
        assert sum(abs(x-m*w) for x,m,w in zip(z,s,g)) <= sum(
            abs(k-m) for m,w in zip(s,g) if w)
        stats['trials'] += 1
        stats['tight_nonzero'] += int(0 < errors == sum(abs(k-m) for m in s))


if __name__ == '__main__':
    stats = Counter()
    for n in (2,4):
        for rank in matroids(n):
            if rank[-1]*2 == n and all(2*r >= u.bit_count() for u,r in enumerate(rank)):
                stats['matroids'] += 1
                for d,k in [(2,2),(3,1),(4,2),(5,3)]:
                    check(rank,n,d,k,stats)
    print(stats)
