"""Independent grid search on both sides of the transfer/layer identity."""
from itertools import combinations, product
from check_face_flow import families


def check():
    n = 4
    bits = [1 << i for i in range(n)]
    sets = range(1 << n)
    arrows = list(combinations(range(n), 2))  # cheaper endpoint first
    starts = []
    for bases in families(bits, sets, 2):
        rank = tuple(max((b & x).bit_count() for b in bases) for x in sets)
        if all(2*rank[x] >= x.bit_count() for x in sets):
            starts.append(rank)
    tested = 0
    for prices in product(range(3), repeat=len(arrows)):
        edges = [(i, j, p) for (i, j), p in zip(arrows, prices) if p]
        # No edge crosses a whole cut with more than four half units.
        # Simultaneous moves can temporarily overdraw a coordinate.
        flows = {}

        def extend(k, mass, score):
            if k == len(edges):
                if min(mass) >= 0 and max(mass) <= 2:
                    flows[mass] = max(flows.get(mass, 0), score)
                return
            i, j, p = edges[k]
            for a in range(5):
                new = list(mass)
                new[i] += a
                new[j] -= a
                extend(k+1, tuple(new), score+p*a)

        extend(0, (1,)*n, 0)
        # Any gap larger than two can be compressed.
        layers = [h for h in product(range(7), repeat=n) if min(h) == 0
                  and all(h[i] >= h[j]+p for i, j, p in edges)]
        cuts = [[sum(bit for bit, a in zip(bits, h) if a >= t)
                 for t in range(1, max(h)+1)] for h in layers]
        for rank in starts:
            dual = min(sum(2*rank[x]-x.bit_count() for x in chain) for chain in cuts)
            primal = max(v for m, v in flows.items()
                         if all(sum(a for bit, a in zip(bits, m) if x & bit)
                                <= 2*rank[x] for x in sets))
            assert primal == dual, (rank, prices, primal, dual)
            tested += 1
    print(tested, 'half-basis transfer problems passed')


if __name__ == '__main__':
    check()
