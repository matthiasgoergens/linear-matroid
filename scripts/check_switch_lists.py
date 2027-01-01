"""Check adaptive shortlists with two jobs, three real labels and private fallbacks."""
from itertools import permutations, product


def assignments(rows):
    return [(i, j) for i, j in product(*rows) if i != j]


def key(pair, cost):
    return sorted(cost[i] for i in pair)


def check():
    count = partial = 0
    for mask in range(64):
        rows = [{x for x in range(3) if mask >> (3*j+x) & 1} for j in range(2)]
        full = assignments([xs | {3+j} for j, xs in enumerate(rows)])
        for order in permutations(range(5)):
            cost = {x: i for i, x in enumerate(order)}
            trimmed = [{3+j} for j in range(2)]
            for j, xs in enumerate(rows):
                if xs:
                    trimmed[j].add(min(xs, key=cost.get))
            for x in range(3):
                adj = [j for j in range(2) if x in rows[j]]
                if adj:
                    trimmed[max(adj, key=lambda j: cost[3+j])].add(x)
            short = min(assignments(trimmed), key=lambda a: key(a, cost))
            opt = min(full, key=lambda a: key(a, cost))
            switched = {j for j in range(2) if opt[j] != 3+j}
            winners = set(opt) & set(range(3))
            for match in full:
                if set(match) != set(opt):
                    continue
                e = sum(x not in trimmed[j] for j, x in enumerate(match))
                assert len(set(opt) ^ set(short)) <= 2*e
                for j in switched:
                    x = match[j]
                    if len(rows[j] & winners) == 1 or sum(x in rows[i] for i in switched) == 1:
                        assert x in trimmed[j]
                count += 1
                partial += e > 0
    print(count, 'optimal assignments;', partial, 'with omitted edges')


if __name__ == '__main__':
    check()
