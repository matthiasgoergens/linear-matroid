"""Compare the graphic rejection rule with the two-row rank criterion."""
from itertools import combinations, product, permutations
from collections import Counter
from random import Random
from check_batch_repair import scan, vamos
from check_circuit_birth import binary
from class_selection import predict

rng = Random(707)
stats = Counter()


def check(rank, A, order):
    B = set(order)-A
    key = order.index
    H, lost, err = predict(rank, A, B, lambda ss:[min(s,key=key) for s in ss],
                          lambda ss:[max(s,key=key) for s in ss],
                          lambda a,b:key(a)<key(b),
                          lambda s,k:sorted(s,key=key)[:k], rng)
    G = scan(rank,set(),order)
    assert not G & lost and len(H-G) == err
    P, Y, expected = set(), set(), set()
    threshold = len(A)
    for x in order:
        if any(rank(P | set(t) | {x}) == rank(P | set(t))
               for i in range(3 if x in A else 2) for t in combinations(Y,i)):
            expected.add(x)
        if x not in G and x not in expected:
            threshold = min(threshold, rank(P | Y))
        (P if x in A else Y).add(x)
    assert expected == lost, (order, A, expected, lost)
    assert err <= len(A) - threshold
    stats['cases'] += 1
    stats['needs repair'] += bool(err)
    stats['single rejection covers several copies'] += len(B) > len(lost)


for extra in product(range(8),repeat=3):
    rank = binary((1,2,4)+extra)
    for order in permutations(range(6)):
        if rng.randrange(48) == 0:
            check(rank,set(range(3)),list(order))
for _ in range(1000):
    o = rng.sample(range(8),8)
    check(vamos, scan(vamos,set(),rng.sample(o,8)),o)
for _ in range(250):
    r = rng.randrange(3,10)
    cols = [1<<j for j in range(r)] + [rng.randrange(1<<r) for _ in range(17)]
    check(binary(cols),set(range(r)),rng.sample(range(len(cols)),len(cols)))
# Truncated graphic forest plus bridges, a changing parallel partition.
for _ in range(500):
    r = rng.randrange(4,12)
    A = set(range(r))
    B = set(range(r,2*r))
    k = rng.randrange(1,r-1)
    # k tree edges, r-k free old elements before truncation, and r stars.
    cols = [(1<<j) | (1<<(j+1)) for j in range(k)]
    cols += [1<<(r+j) for j in range(r-k)] + [1<<j for j in range(r)]
    raw = binary(cols)
    before = stats['needs repair']
    check(lambda s:min(r,raw(s)),A,rng.sample(range(2*r),2*r))
    assert stats['needs repair'] == before
print(stats)
assert stats['needs repair'] and stats['single rejection covers several copies']

def all_orders(rank, r, m):
    # Test the exact worst first missed rank over every interleaving
    # with this one order of A. No weight queries are simulated here.
    A = set(range(r))
    B = set(range(r,r+m))
    rho = r
    for i in range(r+1):
        P = set(range(i))
        for s in range(3,m+1):
            for t in combinations(B,s):
                C = set(t)
                if rank(P|C)==i+s-1 and all(rank(P|(C-{x}))==i+s-1 for x in C):
                    rho = min(rho, i+s-1)
    least = r
    for positions in combinations(range(r+m),r):
        for perm in permutations(B):
            ai, bi = iter(range(r)),iter(perm)
            P,Y = set(),set()
            for j in range(r+m):
                x = next(ai) if j in positions else next(bi)
                if rank(P|Y|{x}) == rank(P|Y) and not any(
                    rank(P|set(t)|{x}) == rank(P|set(t))
                    for t in combinations(Y,min(len(Y),2 if x in A else 1))):
                    least = min(least, rank(P|Y))
                    break
                (P if x in A else Y).add(x)
    assert least == rho

for extra in product(range(8),repeat=3):
    all_orders(binary((1,2,4)+extra),3,3)
for extra in [(3,5,6,8),(3,5,9,1),(2,4,8,15),(1,2,4,8)]:
    all_orders(binary((1,2,4,8)+extra),4,4)
print('516 exhaustive interleaving checks passed')
