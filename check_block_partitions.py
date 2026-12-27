"""Brute-force check of FRESH_EYES.md section 12 on small binary matroids.

    nice uv run --no-project python check_block_partitions.py

For every tight order of a random binary matroid on n labels it records the
optimum G, the block partition and the win counts, and asserts

  * the same (G, win counts) never gives two different partitions;
  * sliding a loser to the front of its block makes it a winner.
"""
import itertools
import random


def span_has(basis_vecs, v):
    for b in basis_vecs:  # basis_vecs kept in echelon form (pivot = top bit)
        v = min(v, v ^ b)
    return v == 0


def add(basis_vecs, v):
    for b in basis_vecs:
        v = min(v, v ^ b)
    if v:
        basis_vecs.append(v)
        basis_vecs.sort(reverse=True)
    return bool(v)


def blocks(vecs, order):
    """Winners and blocks of an order, or None if it is not tight."""
    ech, winners, blks = [], [], []
    for pos, e in enumerate(order):
        if add(ech, vecs[e]):
            # tight: nothing later may already lie in the previous flat
            winners.append(e)
            blks.append([e])
        else:
            if not blks:
                return None  # loop
            blks[-1].append(e)
            # e must not lie in the flat before the current winner
            prev = []
            for w in winners[:-1]:
                add(prev, vecs[w])
            if span_has(prev, vecs[e]):
                return None
    return winners, blks


def main():
    rng = random.Random(7)
    total = 0
    for trial in range(40):
        n = rng.choice([6, 7, 8])
        r = rng.choice([2, 3, 4])
        vecs = [rng.randrange(1, 1 << r) for _ in range(n)]
        seen = {}
        parts = set()
        for order in itertools.permutations(range(n)):
            res = blocks(vecs, order)
            if res is None:
                continue
            winners, blks = res
            part = frozenset(frozenset(b) for b in blks)
            key = (frozenset(winners),
                   tuple(sorted((b[0], len(b) - 1) for b in blks)))
            assert seen.setdefault(key, part) == part, (vecs, order)
            parts.add(part)
            # blockmate lemma: slide each loser to the front of its block
            for b in blks:
                for y in b[1:]:
                    new = [e for e in order if e != y]
                    new.insert(new.index(b[0]), y)
                    ech = []
                    for e in new:
                        won = add(ech, vecs[e])
                        if e == y:
                            assert won, (vecs, order, y)
                            break
            total += 1
        assert len(parts) <= 4 ** n
        print("n=%d rank<=%d: %d partitions, %d (G, counts) keys"
              % (n, r, len(parts), len(seen)))
    print("checked %d tight orders" % total)


if __name__ == "__main__":
    main()
