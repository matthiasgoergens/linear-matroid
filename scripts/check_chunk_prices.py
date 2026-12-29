"""Audit chunk prices for SEAL. Labels 1..n are in true rank order."""
from random import Random


def close(winners, incoming, threshold, both):
    live = [{b} for b in winners]
    closed = []
    for y in sorted(incoming):
        joined = [A for A in live if A & incoming[y]]
        live = [A for A in live if not A & incoming[y]]
        block = {y}.union(*joined)
        if (len(block) >= threshold and
                min(len(block & winners), len(block - winners)) >= both):
            closed.append((block, y))
        else:
            live.append(block)
    return closed, live


def chains(dag):
    # Minimum chain cover via matching on the transitive closure.
    reach = [set(row) for row in dag]
    for i in reversed(range(len(dag))):
        for j in dag[i]:
            assert i < j
            reach[i].update(reach[j])
    prev = {}

    def extend(i, visited):
        for j in sorted(reach[i] - visited):
            if j in visited:
                continue
            visited.add(j)
            if j not in prev or extend(prev[j], visited):
                prev[j] = i
                return True
        return False

    for i in range(len(dag)):
        extend(i, set())
    nxt = {i: j for j, i in prev.items()}
    paths = []
    for i in range(len(dag)):
        if i not in prev:
            path = [i]
            while path[-1] in nxt:
                path.append(nxt[path[-1]])
            paths.append(path)
    assert sorted(i for path in paths for i in path) == list(range(len(dag)))
    return paths


def audit(winners, incoming, threshold, both):
    n = len(winners) + len(incoming)
    closed, terminal = close(winners, incoming, threshold, both)
    blocks = [A for A, _ in closed] + terminal
    owner = {x: i for i, A in enumerate(blocks) for x in A}
    dag = [set() for _ in closed]
    crossing = {y: {b for b in row if owner[b] != owner[y]}
                for y, row in incoming.items()}
    for y, sources in crossing.items():
        for b in sources:
            i, j = owner[b], owner[y]
            assert i < len(closed) and i < j and closed[i][1] < y
            if j < len(closed):
                dag[i].add(j)
    paths = chains(dag)
    width = max(1, len(paths))
    results = []
    for t in {width, min(n, max(width, 2*threshold)), n}:
        chunks = []
        size = 0
        for i, (A, _) in enumerate(closed):
            if not chunks or size + len(A) > t:
                chunks.append([])
                size = 0
            chunks[-1].append(i)
            size += len(A)
        # Unary counts over the public chains, with zero padding to t.
        offsets = [0]*len(paths)
        bits = 0
        for C in chunks:
            decoded = set()
            bits += t
            for j, path in enumerate(paths):
                count = len(set(path).intersection(C))
                bits += count
                decoded.update(path[offsets[j]:offsets[j]+count])
                offsets[j] += count
            assert decoded == set(C)
        assert bits <= 4*n
        chunk = {i: j for j, C in enumerate(chunks) for i in C}
        ends = [closed[C[-1]][1] for C in chunks]
        price = {b: ends[chunk[owner[b]]] if owner[b] in chunk else n for b in winners}
        assert all(b <= price[b] for b in winners)
        exceptional = two = 0
        for y, sources in crossing.items():
            j = max((chunk[owner[b]] for b in sources), default=-1)
            cutoff = j if j < 0 or len(chunks[j]) == 1 else j-1
            p = ends[cutoff] if cutoff >= 0 else 0
            assert p < y
            failing = {b for b in sources if price[b] > p}
            for b in failing:
                assert owner[b] in chunk and chunk[owner[b]] == j
                assert len(chunks[j]) >= 2 and sum(len(blocks[i]) for i in chunks[j]) <= t
            exceptional += len(failing)
            # Group all winners in one chunk together, each terminal separately.
            def group(b):
                return chunk.get(owner[b], len(chunks)+owner[b])

            groups = {group(b) for b in incoming[y] if price[b] > p}
            assert len(groups) <= 2
            two += len(groups) == 2
        results.append((exceptional, two))
    return results


if __name__ == '__main__':
    results = []
    rules = [(2, 1), (3, 1), (4, 2)]
    for n in range(1, 6):
        for mask in range(1 << n):
            winners = {i+1 for i in range(n) if mask >> i & 1}
            others = set(range(1, n+1)) - winners
            pairs = [(b, y) for b in winners for y in others if b < y]
            for bits in range(1 << len(pairs)):
                incoming = {y: set() for y in others}
                for i, (b, y) in enumerate(pairs):
                    if bits >> i & 1:
                        incoming[y].add(b)
                for rule in rules:
                    results.extend(audit(winners, incoming, *rule))
    rng = Random(188)
    for _ in range(600):
        labels = set(range(1, rng.randint(12, 40)+1))
        winners = {x for x in labels if rng.randrange(2)}
        p = rng.uniform(0.05, 0.75)
        incoming = {y: {b for b in winners if b < y and rng.random() < p}
                    for y in labels - winners}
        for rule in rules:
            results.extend(audit(winners, incoming, *rule))
    exceptions, two = map(sum, zip(*results))
    assert exceptions and two
    print(f"{len(results)} chunkings passed, {exceptions} crossing exceptions, "
          f"{two} two-group outsiders.")
