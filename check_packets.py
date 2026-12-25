"""Compare the cached packet frontier to full scans and test graph containment."""
from random import Random
from packet_frontier import Packets
from check_run_frontier import check

rng = Random(1701)
total = 0
for i in range(3000):
    n = rng.randrange(2, 100)
    edges = [tuple(rng.sample(range(n), 2)) for _ in range(rng.randrange(1, 5*n))]
    total += check(n, edges, rng.randrange(2, n+1), (1, 2, 64)[i%3], frontier=Packets)
print('3000 graphs,', total, 'exceptions')

for trial in range(100):
    base = (1, 2, 8, 64)[trial%4]
    q = Packets(base)
    birth = {}
    out = []
    keys = list(range(2048))
    rng.shuffle(keys)
    for s, x in enumerate(keys, 1):
        birth[x] = len(out)
        q.add(x)
        if rng.random() < .5:
            want = min(p.last.key for row in q.bins for p in row)
            del birth[q.pop()]
            out.append(want)
        if s % 113 == 0 or s == len(keys):
            bad = {y for y, t in birth.items() if y < max(out[t:], default=-1)}
            assert bad <= set(q.flags())
            assert 4*base*len(set(q.flags())) <= 3*s
    while birth:
        del birth[q.pop()]
    assert q.pop() is None
    assert q.scans <= 1000*base*len(keys)
print('100 mixed traces and drains')
