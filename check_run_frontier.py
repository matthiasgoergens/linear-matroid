"""Reference checks only. Scan run heads and use Kruskal for the exact subcalls."""
from heapq import merge
from random import Random

class Runs:
    def __init__(self, exact):
        self.levels = []
        self.exact = exact
        self.birth = {}
        self.out = []
        self.history = []
        self.leaves = {}

    def add(self, key):
        self.birth[key] = len(self.out)
        leaf = object()
        self.leaves[key] = leaf
        run = [(key, [key], leaf)]
        i = 0
        while True:
            if len(self.levels) == i:
                self.levels.append([])
            level = self.levels[i]
            level.append(run)
            if len(level) < 4:
                return
            run = list(merge(*level, reverse=True))
            level.clear()
            i += 1
            if i > self.exact:
                paired = []
                links = []
                for j in range(0, len(run), 2):
                    key1, group, hi = run[j]
                    if j+1 < len(run):
                        group.extend(run[j+1][1])
                    parent = object()
                    links.append((parent, hi, run[j+1][2] if j+1 < len(run) else None))
                    paired.append((key1, group, parent))
                self.history.append(links)
                run = paired

    def pop(self):
        run = min((r for level in self.levels for r in level if r),
                  key=lambda r: r[-1][0], default=None)
        if run is None:
            return None
        rep = run[-1][0]
        x = run[-1][1].pop()
        if not run[-1][1]:
            run.pop()
        self.out.append(rep)
        del self.birth[x]
        return x

    def structurally_flagged(self):
        # IDs only. Lists are stored largest first, so visit in reverse.
        safe = {node for level in self.levels for run in level for _, _, node in run}
        for links in reversed(self.history):
            seen = False
            for parent, hi, lo in reversed(links):
                if parent in safe:
                    safe.add(hi)
                    if seen and lo is not None:
                        safe.add(lo)
                    seen = True
        return {x for x in self.birth if self.leaves[x] not in safe}

    def inversions(self):
        suffix = [-1]
        for x in reversed(self.out):
            suffix.append(max(x, suffix[-1]))
        return {x for x, t in self.birth.items() if x < suffix[-1-t]}

    def audit(self):
        bad = self.inversions()
        flags = self.structurally_flagged()
        assert bad <= flags
        assert 2 * 4**self.exact * len(flags) <= len(self.birth)+len(self.out)
        return flags

def forest(edges, ends, labels):
    p = list(labels)
    def root(v):
        while p[v] != v:
            v = p[v]
        return v
    answer = set()
    for e in sorted(edges):
        a, b = map(root, ends[e])
        if a != b:
            p[a] = b
            answer.add(e)
    return answer

def check(n, ends, limit, exact, bridge=False, frontier=Runs, terminal=None):
    adj = [[] for _ in range(n)]
    for e, (a,b) in enumerate(ends):
        adj[a].append(e)
        adj[b].append(e)
    labels = list(range(n))
    dead = {v for v in labels if len(adj[v]) > limit}
    exceptions, keep = set(), set()
    for start in range(n):
        if start in dead:
            continue
        q = frontier(exact)
        live = {start}
        inside = set()
        v = start
        last = target = start
        while len(live) < limit:
            for e in adj[v]:
                a,b = ends[e]
                if e not in exceptions and (a not in live or b not in live):
                    q.add(e)
            if bridge and start == 0:
                # Take 2 before 1 in the first pair.
                q.levels[3][0][-1][1].reverse()
            while True:
                e = q.pop()
                if e is None:
                    break
                a,b = ends[e]
                v = a if b in live else b
                if v not in live:
                    break
            if e is None:
                break
            last = labels[v]
            if v in dead:
                target = labels[v]
                break
            live.add(v)
        local = live | {target}
        for v in live:
            for e in adj[v]:
                a,b = ends[e]
                if e not in exceptions and labels[a] in local and labels[b] in local:
                    inside.add(e)
        tree = forest(inside, ends, labels)
        keep.update(tree)
        if terminal is None:
            exceptions.update(q.audit() - inside)
        else:
            flags = terminal(last, tree, live, local, adj, ends, labels, exceptions)
            if hasattr(q, "audit"):
                assert flags <= q.audit() - inside
            exceptions.update(flags)
        dead.update(live)
        for v in live:
            labels[v] = target
    edges = set(range(len(ends)))
    candidate = keep | exceptions | forest(edges-exceptions, ends, labels)
    if bridge:
        assert exceptions == {0}
        assert len(forest(candidate - exceptions, ends, range(n))) == n-2
    assert forest(edges, ends, range(n)) <= candidate, (n,limit,exact,ends,labels,keep,exceptions,forest(edges,ends,range(n))-candidate)
    return len(exceptions)

if __name__ == '__main__':
    # Terminal check needs the handle 10 even though the edge taken weighs 2.
    q = Runs(0)
    for x in [2, 10, 11, 12]:
        q.add(x)
    # The order within each pair is arbitrary. Choose the heavier first.
    q.levels[1][0][-1][1].reverse()
    assert q.pop() == 10
    for x in [5, 13, 14, 15]:
        q.add(x)
    assert q.pop() == 2 and q.inversions() == {5}
    assert {5} <= q.audit()
    # A first low child can be flagged even with no inversions.
    q = Runs(0)
    for x in range(4):
        q.add(x)
    assert not q.inversions() and q.audit() == {0}
    # Root 0 has degree 64. Vertex 2 is dead with degree 65.
    star = [(0,i) for i in range(1,65)] + [(2,i) for i in range(65,129)]
    check(129, star, 64, 2, bridge=True)
    rng = Random(245)
    total = 0
    for i in range(3000):
        n = rng.randrange(2, 100)
        ends = [(rng.randrange(n),rng.randrange(n)) for _ in range(rng.randrange(1,5*n))]
        ends = [(a,b) for a,b in ends if a != b]
        total += check(n, ends, rng.randrange(2, n+1), i%3)
    print('3000 graphs,', total, 'exceptions')
    for i in range(500):
        q = Runs(i%3)
        keys = list(range(1024))
        rng.shuffle(keys)
        for x in keys:
            q.add(x)
            if rng.random() < .55:
                q.pop()
            if rng.randrange(64) == 0:
                q.audit()
        q.audit()
    print('500 mixed run traces')
