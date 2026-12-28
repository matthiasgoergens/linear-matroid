"""Test the evolving certificates, not just final weights."""
from collections import Counter
from random import Random

from check_batch_repair import scan, vamos
from check_circuit_birth import binary
from support_elimination import solve, minimal


def check(rank, B, seq, blocks, rng, counts, prescribed=None):
    goal = scan(rank, set(), seq)
    pos = {x: i for i, x in enumerate(seq)}
    D, T = {}, {}
    for x in seq:
        D[x] = set()
        if prescribed is not None:
            if x not in B:
                T[x] = prescribed[x]
        elif x not in B:
            D[x] = {y for y in seq[:pos[x]] if rng.randrange(3) == 0}
            T[x] = minimal(rank, x, D[x], B)
    passed = Counter()

    def audit(method, U, S, W, kept, fixed, R, prior, support):
        counts[method] += 1
        counts['passes'] += len(kept)
        passed.update(kept)
        assert W <= fixed <= goal <= fixed | prior.keys()
        assert rank(fixed | R) == len(fixed) + len(R) == len(B)
        assert support.keys() == prior.keys() - R
        assert len(kept) <= len(S)
        assert sum(len(support[x]) > 1 for x in kept) <= max(0, len(S)-1)
        for x, d in prior.items():
            assert d <= prior.keys() and all(pos[y] < pos[x] for y in d)
            if x in support:
                assert support[x] <= R
                a = fixed | d | support[x]
                assert rank(a | {x}) == rank(a)

    got = solve(rank, B, D, T, blocks, lambda a,b: pos[a] < pos[b], rng, audit)
    assert got == goal
    counts['repeated'] += sum(n > 1 for n in passed.values())


def cubic(rng):
    # Triangular prism. Two incidence rows and two private rows per edge.
    edges = [(i, (i+1)%3) for i in range(3)] + [(i, i+3) for i in range(3)]
    edges.extend([(i+3, (i+1)%3+3) for i in range(3)])
    stars = [set() for _ in range(6)]
    blocks, triples = [], []
    for i, (a,b) in enumerate(edges):
        p,q,u,v = range(4*i, 4*i+4)
        stars[a].add(p)
        stars[b].add(q)
        blocks.append({u,v})
        triples.extend([{u,v,p}, {u,v,q}, {u,p,q}])
    triples.extend(stars)
    r = 4*len(edges)
    B = set(range(r))
    blocks.append(set().union(*stars))
    data = [1 << i for i in range(r)] + [sum(1 << i for i in t) for t in triples]
    rank = binary(data)
    counts = Counter()
    for _ in range(40):
        check(rank,B,rng.sample(range(len(data)),len(data)),blocks,rng,counts,
              dict(enumerate(triples,r)))
    assert counts['sort'] == 0 and counts['transpose'] == 40
    print('40 prism instances', dict(counts))


def main():
    rng, counts = Random(2408), Counter()
    for _ in range(2000):
        B = scan(vamos, set(), rng.sample(range(8), 8))
        a = set(rng.sample(sorted(B), rng.randrange(1,4)))
        check(vamos, B, rng.sample(range(8),8), [a, B-a], rng, counts)
        r = rng.randrange(6, 14)
        rank = binary([1 << i for i in range(r)] + [rng.randrange(1 << r) for _ in range(8)])
        todo = rng.sample(range(r), r)
        blocks = []
        while todo:
            size = rng.randrange(1, 6)
            blocks.append(set(todo[:size]))
            todo = todo[size:]
        check(rank, set(range(r)), rng.sample(range(r+8),r+8), blocks,rng,counts)
    print('4000 instances', dict(counts))
    cubic(rng)


if __name__ == '__main__':
    main()
