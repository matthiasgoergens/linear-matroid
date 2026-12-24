"""Reference comparison experiment for PIVOTS.md. Python 3.10+.

Quotas are in postorder. A label with owner -1 is unconstrained.
All structural operations are free in the comparison model. This code
favours readability over RAM time and uses recursion on pivot ranges.
"""


class Counter:
    def __init__(self, weights):
        self.weights = weights
        self.comparisons = 0

    def heavier(self, x, y):
        self.comparisons += 1
        return (self.weights[x], x) > (self.weights[y], y)


def reference(parents, caps, owner, weights):
    """Independent bottom-up truncation, with one bit per priority rank."""
    order = sorted(range(len(weights)), key=lambda x: (weights[x], x))
    bags = [0] * (len(parents) + 1)  # -1 is the unrestricted output
    for i, x in enumerate(order):
        bags[owner[x]] |= 1 << i
    for v, p in enumerate(parents):
        bits = bags[v]
        for _ in range(bits.bit_count() - caps[v]):
            bits &= bits - 1
        bags[p] |= bits
    return {x for i, x in enumerate(order) if bags[-1] >> i & 1}


def solve(parents, caps, owner, counter, rng):
    """Uniform pivots when rng.choice is uniform. Only heavier reads keys."""
    # Keep original node IDs, linking only to surviving ancestors.
    def normalise(labels, attach, rules):
        available = dict.fromkeys(rules, 0)
        for x in labels:
            if attach[x] != -1:
                available[attach[x]] += 1
        live = {}
        for v, (p, cap) in rules.items():
            if available[v] > cap:
                live[v] = cap
            if p != -1:
                available[p] += min(available[v], cap)

        nearest = {-1: -1}
        root = {-1: -1}
        groups, nodes = {}, {}
        for v in reversed(rules):
            a = nearest[rules[v][0]]
            nearest[v] = a
            if v in live:
                nearest[v] = v
                root[v] = None if not live[v] else (v if a == -1 else root[a])
                if root[v] is not None:
                    nodes.setdefault(root[v], {})[v] = (a, live[v])
        winner = set()
        home = {}
        for x in labels:
            a = nearest[attach[x]]
            if a == -1:
                winner.add(x)
            elif root[a] is not None:
                home[x] = a
                groups.setdefault(root[a], []).append(x)
        for r, block in groups.items():
            local = {v: nodes[r][v] for v in reversed(nodes[r])}
            winner.update(partition(block, home, local))
        return winner

    def partition(labels, home, rules):
        pivot = rng.choice(labels)
        high, low = [pivot], []
        for x in labels:
            if x != pivot:
                (high if counter.heavier(x, pivot) else low).append(x)
        if not low:
            return normalise(high[1:], home, rules)
        chosen = normalise(high, home, rules)
        used = dict.fromkeys(rules, 0)
        for x in chosen:
            used[home[x]] += 1
        residual = {}
        for v, (p, cap) in rules.items():
            residual[v] = p, cap - used[v]
            if p != -1:
                used[p] += used[v]
        return chosen | normalise(low, home, residual)

    return normalise(range(len(owner)), owner, dict(enumerate(zip(parents, caps))))
