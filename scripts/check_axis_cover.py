"""Small coordinate-line examples. Check witness and exposure counts."""
from itertools import product
from random import Random


def check(d, levels, t, rng):
    digits = list(product(range(levels), range(2*t)))
    keys = list(product(digits, repeat=d))
    n = len(keys)
    rows = {}
    groups = []
    for i in range(d):
        lines = {}
        for x in keys:
            name = x[i][0], x[:i]+x[i+1:]
            lines.setdefault(name, []).append(x)
        groups.append(lines)
    for u in keys:
        row = {u}
        for i, (level, slot) in enumerate(u):
            if level+1 < levels:
                line = groups[i][level+1, u[:i]+u[i+1:]]
                row.update(line[:t])
                row.add(line[slot])
        assert all(v == u or sum(l for l, _ in v) > sum(l for l, _ in u) for v in row)
        rows[u] = row
    seen = set()
    for lines in groups:
        for line in lines.values():
            for a in line:
                for b in line:
                    if a < b:
                        assert (a, b) not in seen
                        seen.add((a, b))

    for _ in range(60):
        axis = rng.randrange(d)
        lines = groups[axis]
        middle = []
        blockers = {}
        for name in sorted(lines, key=lambda g: (-g[0], g[1])):
            line = lines[name]
            b = rng.choice(line[:t])
            blockers[name] = b
            middle.extend([b] + line[t:] + [x for x in line[:t] if x != b])
        size = max(1, n//64)
        screens = rng.sample(keys, 2*size)
        early, late = set(screens[:size]), set(screens[size:])
        order = screens[:size]+[x for x in middle if x not in early|late]+screens[size:]
        rank = {x: j for j, x in enumerate(order)}
        for i, gl in enumerate(groups):
            votes = [rank[line[0]] > rank[gl[levels-1, rest][0]]
                     for (h, rest), line in gl.items() if h == 0 and
                     line[0] not in early|late and gl[levels-1, rest][0] not in early|late]
            assert all(v == (i == axis) for v in votes)

        def count(k):
            return len({min(r-k, key=rank.get) for r in rows.values() if r-k})

        k = early.copy()
        for line in lines.values():
            cand = set(line[:t]) - early - late
            if cand:
                k.add(min(cand, key=rank.get))
        assert len(k) <= size + len(lines)
        assert count(k) >= (levels-1)*n//(2*levels) - 2*size
        for _ in range(6):
            k = set(rng.sample(keys, rng.randrange(n//3+1)))
            lost = sum(b in k or b in late for b in blockers.values())
            assert count(k) <= n//levels + len(lines) + len(early) + 2*t*lost
    print(d, levels, t, n, 'keys passed')


if __name__ == '__main__':
    rng = Random(251)
    for params in [(2, 4, 3), (3, 3, 2), (4, 2, 2)]:
        check(*params, rng)
