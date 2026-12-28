"""Check the slot-basis peeling certificate, including all possible omissions."""
from itertools import combinations
from random import Random


def assign(edges, t):
    owner = {}

    def augment(e, used):
        for x in e:
            for j in range(t+1):
                slot = x, j
                if slot in used:
                    continue
                used.add(slot)
                if slot not in owner or augment(owner[slot], used):
                    owner[slot] = e
                    return True
        return False

    return all(augment(e, set()) for e in edges)


def peel(n, edges, t):
    live = set(range(n))
    while True:
        degree = dict.fromkeys(live, 0)
        for a, b in edges:
            if a in live and b in live:
                degree[a] += 1
                degree[b] += 1
        drop = {v for v in live if degree[v] <= t}
        if not drop:
            return live
        live -= drop


def main():
    checked = omitted = mixed = 0
    for n, t in [(6, 0), (6, 1)]:
        universe = list(combinations(range(n), 2))
        for k in range((t+1)*n+1):
            for basis in combinations(universe, k):
                if not assign(basis, t):
                    continue
                core = peel(n, basis, t)
                checked += 1
                # All omitted active edges have to be among these. Testing
                # their union suffices since the core is monotone.
                extras = [e for e in universe if e not in basis and
                          not assign(basis+(e,), t)]
                assert all(set(e) <= core for e in extras)
                assert peel(n, list(basis)+extras, t) == core
                omitted += len(extras)
                mixed += bool(extras and len(core) < n)
    print(checked, 'independent sets;', omitted, 'possible omissions;',
          mixed, 'sets with omissions and peeling')
    rng = Random(472)
    for _ in range(500):
        t = rng.randrange(1, 5)
        n = 4*(t+1)+9
        dense = list(combinations(range(n-7), 2))
        rng.shuffle(dense)
        graph = dense + [(i-1, i) for i in range(n-7, n)]
        basis = []
        for edge in graph:
            if assign(basis + [edge], t):
                basis.append(edge)
        core = peel(n, basis, t)
        assert core == peel(n, graph, t)
        assert all(set(e) <= core for e in set(graph) - set(basis))
    print('500 dense graphs with attached paths passed')


if __name__ == '__main__':
    main()
