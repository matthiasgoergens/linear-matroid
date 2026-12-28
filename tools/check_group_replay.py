"""Exhaust four-label expiry groups, including pivots as sampled proxies."""
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from check_expiry import dates
from check_seal import parts


def subsets(items):
    for bits in product((0, 1), repeat=len(items)):
        yield tuple(x for x, b in zip(items, bits) if b)


def main():
    vs = tuple(range(4))  # true increasing order
    samples = tuple(map(set, subsets(vs)))
    cases = hits = ties = 0
    for edges in subsets(tuple(combinations(vs, 2))):
        decoded = {}
        for pivots in subsets(vs):
            p = [sum(j < x for j in pivots) for x in vs]
            for u in product(*(range(i, len(pivots)+1) for i in p)):
                date, code = dates(p, u, edges)
                groups = parts(vs, [(x, y) for x, y in edges if date[x] == date[y]])[0]
                # In particular the decoder must see no pivot mask or bounds.
                partition = frozenset(map(frozenset, groups))
                assert decoded.setdefault(code, partition) == partition
                cases += 1
                for group in groups:
                    if len(group) == 1:
                        continue
                    for sample in samples:
                        pool = group & sample
                        if not pool:
                            continue
                        proxy = max(pool)
                        # For each strict predecessor, take the full suffix
                        # strictly above it as witnesses. This also covers
                        # hits on every shorter suffix containing the proxy.
                        for x in group:
                            if x >= proxy:
                                continue
                            # Strongest possible lower bound for x is p[x].
                            assert p[x] <= p[proxy] <= u[x]
                            hits += 1
                            for j, pivot in enumerate(pivots, 1):
                                if j <= p[x] or j > u[x]:
                                    assert (x < pivot) == (p[proxy] < j)
                                    ties += int(proxy == pivot)
    assert ties > 0
    print(cases, 'cases,', hits, 'proxy checks,', ties, 'pivot equalities')


if __name__ == '__main__':
    main()
