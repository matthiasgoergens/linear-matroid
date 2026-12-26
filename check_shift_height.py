"""Check simultaneous translation matchings and fair sign exposure under Horn closure."""
from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random


def matching(indices, j):
    def shift(v):
        return v[:j] + ((v[j] + 1) % 3,) + v[j+1:]

    return [(('L', v, c), ('R', shift(v), c))
            for v in indices for c in (0, 1)]


def lex(port, reverse):
    bank, v, c = port
    return tuple(2-x if flip else x for x, flip in zip(v, reverse)), bank, c


def geometry(d, stats):
    indices = list(product(range(3), repeat=d))
    stages = [matching(indices, j) for j in range(d)]
    ports = {p for e in stages[0] for p in e}
    assert len(ports) == 4 * len(indices)
    assert len(set().union(*stages)) == d * 2 * len(indices)
    branches = []
    for j, pairs in enumerate(stages):
        assert {p for e in pairs for p in e} == ports
        for rest in product((False, True), repeat=d-1):
            # All sign choices are possible at once because each old edge
            # goes strictly between blocks, never inside one.
            def projected(port):
                bank, v, c = port
                return lex((bank, v[:j] + v[j+1:], c), rest)
            block_order = sorted(pairs, key=lambda e: (projected(e[0]), e[0]))
            block = {p: t for t, pair in enumerate(block_order) for p in pair}
            old = [e for k, stage in enumerate(stages) if k != j for e in stage]
            earlier = {e if block[e[0]] < block[e[1]] else e[::-1] for e in old}
            assert all(block[a] < block[b] for a, b in earlier)
            signs = []
            for choice in (False, True):
                reverse = rest[:j] + (choice,) + rest[j:]
                pos = {p: i for i, p in enumerate(sorted(ports, key=lambda p: lex(p, reverse)))}
                assert all(pos[a] < pos[b] for a, b in earlier)
                signs.append(tuple(int(pos[a] > pos[b]) for a, b in pairs))
                stats['digit completions'] += 1
            assert all(a != b for a, b in zip(*signs))
            branches.append((earlier, pairs, signs))
            stats['contexts'] += 1
    return branches


def exposure(rng, branch, stats):
    earlier, pairs, signs = branch
    # Atoms are directed comparisons, encoded as distinct bits.
    atoms = {e: 1 << i for i, e in enumerate(
        e for pair in sorted(earlier) + pairs for e in (pair, pair[::-1]))}
    base = sum(atoms[e] for e in earlier)
    tests = [(atoms[e], atoms[e[::-1]]) for e in pairs]
    n = len(tests)
    pool = list(atoms.values())
    rules = [(sum(rng.sample(pool, rng.choice([1, 2, 2, 3]))), rng.choice(pool))
             for _ in range(rng.randrange(1, 3*len(pool)))]
    rules += [(0, rng.choice(pool)) for _ in range(rng.randrange(n//2+1))]

    @lru_cache(None)
    def close(s):
        while True:
            old = s
            for premise, result in rules:
                if s & premise == premise:
                    s |= result
            if old == s:
                return s

    def visit(i, revealed, skipped, part0, part1):
        # Return sums over all remaining signs, including skipped bits.
        known = close(base | revealed)
        if i == n:
            assert known == close(base | revealed | skipped)
            assert not (part0 & part1)
            return 0, 0
        left, right = tests[i]
        if (left | right) & known == left | right:
            # Both signs already follow. Later probes need neither bit.
            stats['hidden nodes'] += 1
            a, b = visit(i+1, revealed, skipped | left | right, part0, part1)
            return 2*a, 2*b
        queries = 1 << (n-i)
        gains = 0
        for answer, atom in enumerate(tests[i]):
            parts = [part0, part1]
            if not (atom & known):
                gains += 1 << (n-i-1)
                direction = int(answer != signs[0][i])
                assert answer == signs[direction][i]
                # Replaying just the sublist for this branch is legal.
                assert not (atom & close(base | parts[direction]))
                parts[direction] |= atom
            a, b = visit(i+1, revealed | atom, skipped, *parts)
            queries += a
            gains += b
        assert queries <= 2*gains
        return queries, gains

    q, g = visit(0, 0, 0, 0, 0)
    stats['Horn systems'] += 1
    stats['sign words'] += 1 << n
    stats['query sum'] += q
    stats['gain sum'] += g
    close.cache_clear()


def interleave(rng, d, stats):
    indices = list(product(range(3), repeat=d))
    stages = [matching(indices, j) for j in range(d)]
    ports = sorted(p for e in stages[0] for p in e)
    priority = dict(zip(ports, rng.sample(range(len(ports)), len(ports))))
    reverse = tuple(rng.randrange(2) for _ in range(d))
    edges = {e if lex(e[0], reverse) < lex(e[1], reverse) else e[::-1]
             for stage in stages for e in stage}
    pool = sorted(edges | {e[::-1] for e in edges})
    rules = [(set(rng.sample(pool, rng.randrange(1, 4))), rng.choice(pool))
             for _ in range(len(pool))]

    def closure(s):
        s = set(s)
        while True:
            n = len(s)
            for prem, z in rules:
                if prem <= s:
                    s.add(z)
            if len(s) == n:
                return s

    selected = []
    for stage in stages:
        past = edges - set(stage) - {e[::-1] for e in stage}
        for e in sorted(stage, key=lambda p: min(map(priority.get, p))):
            if rng.randrange(2):
                e = e[::-1]
            if e not in closure(past):
                past.add(e)
                if e in edges and priority[e[0]] < priority[e[1]]:
                    selected.append(e)
    history = set()
    for e in sorted(selected, key=lambda p: (-priority[p[0]],lex(p[1], reverse)), reverse=True):
        assert e not in closure(history)
        history.add(e)
    stats['interleaved cells'] += len(selected)


if __name__ == '__main__':
    rng = Random(6375)
    stats = Counter()
    for d in range(1, 5):
        branches = geometry(d, stats)
        if d <= 3:
            for _ in range(40):
                interleave(rng, d, stats)
        if d <= 2:
            for branch in branches:
                for _ in range(80 if d == 1 else 3):
                    exposure(rng, branch, stats)
    print(dict(stats))
