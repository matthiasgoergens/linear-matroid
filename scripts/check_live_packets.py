"""Check the MST frontier with opaque edges and an external emission oracle."""
from random import Random

from packet_frontier import Packets


def trace(base, ranks, pop_rate, rng):
    q = Packets(base)
    live = {}  # id -> (rank, number of prior emissions)
    emissions = []
    comparing = True

    class Edge:
        __slots__ = ()
        __hash__ = None

        def __lt__(self, other):
            assert comparing, "weight comparison in terminal check"
            assert id(self) in live and id(other) in live, "retired edge compared"
            return live[id(self)][0] < live[id(other)][0]

        def __eq__(self, other):
            raise AssertionError("only strict comparisons are available")

    def pop():
        # Record the winning maximum independently of the cached answer.
        winner = min((p for row in q.bins for p in row),
                     key=lambda p: live[id(p.last.key)][0])
        emissions.append(live[id(winner.last.key)][0])
        expected = winner.first.key
        assert q.pop() is expected
        del live[id(expected)]

    def audit():
        nonlocal comparing
        comparing = False
        flagged = [id(edge) for edge in q.flags()]
        comparing = True
        # Verify the representation as well as the final flags.
        seen = set()
        for row in q.bins:
            for packet in row:
                high = live[id(packet.last.key)][0]
                cell = packet.first
                while cell is not None:
                    key = id(cell.key)
                    assert key not in seen and live[key][0] <= high
                    seen.add(key)
                    if cell.link is None:
                        assert cell is packet.last
                    cell = cell.link
        assert seen == live.keys()
        suffix = [-1]
        for value in reversed(emissions):
            suffix.append(max(value, suffix[-1]))
        required = {key for key, (rank, birth) in live.items()
                    if rank < suffix[-1-birth]}
        assert required <= set(flagged) <= live.keys()
        assert len(flagged) == len(set(flagged))
        assert 4 * base * len(flagged) <= 3 * (len(live) + len(emissions))
        return len(required)

    # Keep objects allocated so CPython cannot recycle a retired ID.
    edges = [Edge() for _ in ranks]
    covered = 0
    for i, (edge, rank) in enumerate(zip(edges, ranks), 1):
        live[id(edge)] = rank, len(emissions)
        q.add(edge)
        if rng.random() < pop_rate:
            pop()
        if i % 257 == 0 or i == len(ranks):
            covered += audit()
    while live:
        pop()
        if len(live) % 257 == 0:
            covered += audit()
    assert q.pop() is None
    return covered


if __name__ == '__main__':
    rng = Random(5721)
    total = 0
    for base in (1, 2, 8, 64):
        for rate in (0, .35, .9, 1):
            ranks = list(range(4096))
            rng.shuffle(ranks)
            total += trace(base, ranks, rate, rng)
    assert total > 0
    print("16 opaque-edge traces,", total, "required flags across snapshots")
