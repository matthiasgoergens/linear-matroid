"""Exact integration of score windows using integer heights and offsets.
Allow arbitrary widths. Check the bound against the actual signed gaps.
"""
from itertools import product
from random import Random

from check_batch_repair import scan, vamos
from check_circuit_birth import binary


def check(rank, rng):
    order = list(range(8))
    rng.shuffle(order)
    G = scan(rank, set(), order)
    count = rng.randrange(2, 6)
    blocks = [set(range(i, 8, count)) for i in range(count)]
    c = [rng.randrange(-4, 5) for _ in order]
    w = [rng.randrange(5) for _ in blocks]
    lo = [v-w[x % count] for x, v in enumerate(c)]
    hi = [v+w[x % count] for x, v in enumerate(c)]
    signs = list(product((False, True), repeat=count))
    prefixes = dict.fromkeys(signs, 0)
    fragments = {}
    integral = cuts = 0

    def slack(a):
        return rank(a)-len(a & G)

    for z in range(min(lo), max(hi)):
        S = {x for x in order if lo[x] > z}
        F = {x for x in order if lo[x] <= z < hi[x]}
        unions = {b: {x for x in F if b[x % count]} for b in signs}
        conn = {b: slack(S | u)+slack(S | (F-u))-slack(S)-slack(S | F)
                for b, u in unions.items()}
        best = max(conn, key=conn.get)
        K = conn[best]
        assert len(signs)*K <= 2*sum(conn.values())
        cuts += K > 0
        Y = set()
        for d, block in enumerate(blocks):
            active = F & block
            opposite = F-unions[best] if best[d] else unions[best]
            chosen = scan(rank, S | opposite, [x for x in order if x in active])
            fragments[d,z] = active, chosen
            Y |= chosen
        errors = len((Y ^ G) & F)
        integral += errors
        assert errors <= 2*(slack(S)+slack(S | F))+3*K
        assert len(signs)*errors <= 12*sum(slack(S | u) for u in unions.values())
        for b, u in unions.items():
            prefixes[b] += slack(S | u)

    for b in signs:
        score = [hi[x] if b[x % count] else lo[x] for x in range(8)]
        H = scan(rank, set(), sorted(order, key=score.__getitem__, reverse=True))
        assert prefixes[b] == sum(score[x] for x in H)-sum(score[x] for x in G)
    assert integral*len(signs) <= 12*sum(prefixes.values())

    # A uniform offset modulo the integer spacing samples each height
    # once across offsets. All membership rules are constant on [z,z+1).
    fixed, guess = set(), set()
    total = 0
    for d, width in enumerate(w):
        if not width:
            continue
        keep = rng.randrange(2*width)
        for offset in range(2*width):
            seen, chosen = set(), set()
            for z in range(min(lo), max(hi)):
                if z % (2*width) == offset:
                    active, local = fragments[d,z]
                    assert seen.isdisjoint(active)
                    seen |= active
                    chosen |= local
            assert seen == blocks[d]
            total += len((chosen ^ G) & seen)
            if offset == keep:
                fixed |= seen
                guess |= chosen
    assert total == integral
    rest = scan(rank, guess, [x for x in order if x not in fixed])
    assert len(rest ^ (G-fixed)) <= len(guess ^ (G & fixed))
    return integral, cuts


if __name__ == '__main__':
    rng = Random(743)
    trials = [check(vamos if i%2 else binary([rng.randrange(16) for _ in range(8)]),
                    rng) for i in range(500)]
    print(len(trials), 'instances,', sum(c for _,c in trials),
          'positive cuts,', sum(e for e,_ in trials), 'integrated errors')
