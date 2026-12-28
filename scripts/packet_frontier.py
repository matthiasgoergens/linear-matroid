"""Deterministic MST search frontier. No sorted runs or comparison heap.

Use distinct ordered keys (weight, edge ID) and take packet maxima last.
The graph driver in scripts/check_run_frontier.py uses integer ranks instead.
"""
from dataclasses import dataclass, field


@dataclass(eq=False)
class Cell:
    key: object
    larger: list = field(default_factory=list)
    link: object = None


class Packet:
    def __init__(self, key):
        self.first = self.last = Cell(key)

    def absorb(self, smaller):
        smaller.last.link = self.first
        self.first = smaller.first


class Packets:
    def __init__(self, base=64):
        assert base > 0
        self.base = base
        self.bins = [[]]
        self.digits = [0]
        self.best = [None]
        self.scans = 0

    def _extreme(self, row, largest):
        self.scans += len(row)
        i = 0
        for j in range(1, len(row)):
            if (row[i].last.key < row[j].last.key) == largest:
                i = j
        row[i], row[-1] = row[-1], row[i]
        return row.pop()

    def _repair(self, level):
        # Cache (packet, level, slot) for the whole suffix.
        pick = self.best[level+1] if level+1 < len(self.best) else None
        for i in range(level, -1, -1):
            self.scans += 1 + len(self.bins[i])
            for j, packet in enumerate(self.bins[i]):
                if pick is None or packet.last.key < pick[0].last.key:
                    pick = packet, i, j
            self.best[i] = pick

    def add(self, key):
        self.bins[0].append(Packet(key))
        self.digits[0] += 1
        i = 0
        while self.digits[i] == (self.base if i == 0 else 8):
            row = self.bins[i]
            self.bins[i] = []
            self.digits[i] = 0
            i += 1
            if i == len(self.bins):
                self.bins.append([])
                self.digits.append(0)
                self.best.append(None)
            self.digits[i] += 1  # even an empty batch counts
            if i == 1:
                self.bins[i].extend(row)
            else:
                higher = None
                while row:
                    for j in range(min(4, len(row))):
                        part = self._extreme(row, True)
                        if higher is not None:
                            part.last.larger.append(higher)
                        higher = part.last
                        if j == 0:
                            packet = part
                        else:
                            packet.absorb(part)
                    self.bins[i].append(packet)
        self._repair(i)

    def pop(self):
        if self.best[0] is None:
            return None
        packet, i, j = self.best[0]
        cell = packet.first
        packet.first = cell.link
        cell.link = None
        if packet.first is None:
            row = self.bins[i]
            row[j] = row[-1]
            row.pop()
            self._repair(i)
        return cell.key

    def flags(self):
        """Reachability in the comparison graph, including removed vertices."""
        stack = [p.last for row in self.bins for p in row]
        seen = set()  # cell identities only, replace by mark bits on a RAM
        while stack:
            cell = stack.pop()
            if cell not in seen:
                seen.add(cell)
                stack.extend(cell.larger)
        for row in self.bins:
            for packet in row:
                cell = packet.first
                while cell is not None:
                    if cell not in seen:
                        yield cell.key
                    cell = cell.link

    def audit(self):
        return set(self.flags())  # only for the reference graph driver
