"""Check the unit marker lift and the directed linkage encoding."""
from itertools import combinations, product


def linkage(n, edges, terminals):
    paths = [[] for _ in range(n)]

    def extend(start, v, mask):
        if terminals >> v & 1:
            paths[start].append(mask)
            return
        for a, b in edges:
            if a == v and not mask >> b & 1:
                extend(start, b, mask | (1 << b))

    for i in range(n):
        extend(i, i, 1 << i)

    def best(X, used=0):
        if not X:
            return 0
        first = X & -X
        rest = X ^ first
        ans = best(rest, used)
        for path in paths[first.bit_length()-1]:
            if not path & used:
                ans = max(ans, 1 + best(rest, used | path))
        return ans

    return [best(x) for x in range(1 << n)]


def projected(n, edges, terminals):
    # Each vertex has an input and output bit. Source and internal
    # arcs are rank-one pairs, terminal rows are singletons.
    bit = [1 << i for i in range(2*n)]
    arcs = [(bit[i], bit[n+i]) for i in range(n)]
    arcs += [(bit[n+i], bit[j]) for i, j in edges]
    rows = [a | b for a, b in arcs]
    rows += [bit[n+i] for i in range(n) if terminals >> i & 1]
    quotas = [b for _, b in arcs] + bit[:n]
    vals = []
    for z in range(1 << (2*n)):
        cost = sum(bool(z & r) for r in rows) - sum(bool(z & q) for q in quotas)
        vals.append((z, cost))
    return [min(cost + (x | (z & ((1 << n)-1))).bit_count()
                for z, cost in vals) for x in range(1 << n)]


def check_flow():
    n = 3
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    total = 0
    for size in range(len(pairs)+1):
        for edges in combinations(pairs, size):
            for t in range(1 << n):
                assert linkage(n, edges, t) == projected(n, edges, t)
                total += 1 << n
    return total


def check_markers():
    # A uniform row has one visible basis element and two hidden
    # occurrences. Its extension adds rank-1 many visible copies.
    total = 0
    for ranks in product((1, 2, 3), repeat=3):
        h = 3
        hidden = (3, 6, 5)
        parts = [((1 << r)-1) << sum(ranks[:i]) for i, r in enumerate(ranks)]
        A = sum(p & -p for p in parts)
        D = ((1 << sum(ranks))-1) ^ A

        def g(x):
            return min(sum(min(r, (x & p).bit_count() + (z & s).bit_count())
                           for r, p, s in zip(ranks, parts, hidden)) - z.bit_count()
                       for z in range(8))

        def marker(x, marks):
            return min(h-z.bit_count()+(marks & z).bit_count() +
                       sum(min((x & p).bit_count(), (z & s).bit_count())
                           for p, s in zip(parts, hidden)) for z in range(8))

        for marks in range(8):
            assert marker(0, marks) == marks.bit_count()
        for p, s in zip(parts, hidden):
            assert marker(p, s) == s.bit_count()
        for mask in range(8):
            x = sum(p & -p for i, p in enumerate(parts) if mask >> i & 1)
            assert marker(x | D, 0)-marker(D, 0) == x.bit_count()+g(A ^ x)-g(A)
            total += 1
    return total


if __name__ == '__main__':
    print(check_flow(), 'linkage ranks;', check_markers(), 'correction ranks')
