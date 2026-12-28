"""Local MST exploration. Distinct ordered keys. No merge trees or witnesses."""


class Packet:
    def __init__(self, key):
        self.head = self.tail = [key, None]

    def __lt__(self, other):
        return self.tail[0] < other.tail[0]

    def prepend(self, lo):
        lo.tail[1] = self.head
        self.head = lo.head
        return self


class Rows:
    def __init__(self, scale=32):
        assert scale > 0
        self.scale = scale
        self.rows = []
        self.local = []
        self.best = []
        self.work = 0  # sum of row capacities per packet arrival

    def _repair(self, i):
        self.local[i] = min(self.rows[i], default=None)
        for j in range(i, -1, -1):
            p = self.local[j]
            if j+1 < len(self.rows):
                q = self.best[j+1]
                if q is not None and (p is None or q[0] < p):
                    self.best[j] = q
                    continue
            self.best[j] = None if p is None else (p, j)

    def _put(self, i, packet):
        if i == len(self.rows):
            self.rows.append([])
            self.local.append(None)
            self.best.append(None)
        row = self.rows[i]
        cap = self.scale*(i+1)*(i+2)
        self.work += cap
        row.append(packet)
        if len(row) == cap:
            self.rows[i] = []
            self._repair(i)
            row.sort()
            for j in range(0, cap, 2):
                self._put(i+1, row[j+1].prepend(row[j]))
        else:
            self._repair(i)

    def add(self, key):
        self._put(0, Packet(key))

    def pop(self):
        if not self.best or self.best[0] is None:
            return None
        p, i = self.best[0]
        key, p.head = p.head
        if p.head is None:
            self.rows[i].remove(p)
            self._repair(i)
        return key

class Frontier(Rows):
    """Instrument the old emission audit for comparison with the tree test."""
    def __init__(self, scale=32):
        super().__init__(scale)
        self.events = []

    def add(self, key):
        self.events.append((key, None))
        super().add(key)

    def pop(self):
        if self.best and self.best[0] is not None:
            p, _ = self.best[0]
            self.events.append((p.head[0], p.tail[0]))
        return super().pop()

    def audit(self):
        # A stack of removed IDs would require a membership test. Instead
        # give each edge a live bit in a RAM implementation (a set here).
        removed, bad = set(), set()
        high = None
        for key, emission in reversed(self.events):
            if emission is None:
                if key not in removed and high is not None and key < high:
                    bad.add(key)
            else:
                removed.add(key)
                if high is None or high < emission:
                    high = emission
        count = len(self.events)-len(removed)
        assert self.scale*len(bad) <= count
        assert self.work <= 16*self.scale*count
        return bad


if __name__ == '__main__':
    from random import Random
    from check_run_frontier import check

    rng = Random(834)
    for scale in (1, 2, 32):
        total = 0
        for _ in range(1000):
            n = rng.randrange(2, 100)
            ends = [tuple(rng.sample(range(n), 2)) for _ in range(rng.randrange(1, 6*n))]
            total += check(n, ends, rng.randrange(2, n+1), scale, frontier=Frontier)
        print(scale, '1000 graphs, saved exceptions', total)
        q = Frontier(scale)
        keys = list(range(32768))
        rng.shuffle(keys)
        live = set()
        for x in keys:
            live.add(x)
            q.add(x)
            if rng.random() < .41:
                live.remove(q.pop())
            if x % 2048 == 0:
                assert q.audit() <= live
        while live:
            live.remove(q.pop())
        assert q.pop() is None and not q.audit()
        print(len(q.rows), 'levels, work per arrival', q.work/len(keys))
