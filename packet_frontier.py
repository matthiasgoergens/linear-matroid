"""Deterministic MST search frontier. No sorted runs or comparison heap.

Use distinct ordered keys (weight, edge ID) and keep emitted handles alive.
The graph driver in check_run_frontier.py uses integer ranks instead.
"""
from dataclasses import dataclass


@dataclass
class Cell:
    key: object
    birth: int
    link: object = None


class Packet:
    def __init__(self, key, birth):
        self.handle = key
        self.first = self.last = Cell(key, birth)

    def absorb(self, smaller):
        self.last.link = smaller.first
        self.last = smaller.last


class Packets:
    def __init__(self, base=64):
        assert base > 0
        self.base = base
        self.bins = [[]]
        self.digits = [0]
        self.best = [None]
        self.out = []
        self.scans = 0

    def _extreme(self, row, largest):
        self.scans += len(row)
        i = 0
        for j in range(1, len(row)):
            if (row[i].handle < row[j].handle) == largest:
                i = j
        row[i], row[-1] = row[-1], row[i]
        return row.pop()

    def _repair(self, level):
        # Cache (packet, level, slot) for the whole suffix.
        pick = self.best[level+1] if level+1 < len(self.best) else None
        for i in range(level, -1, -1):
            self.scans += 1 + len(self.bins[i])
            for j, packet in enumerate(self.bins[i]):
                if pick is None or packet.handle < pick[0].handle:
                    pick = packet, i, j
            self.best[i] = pick

    def add(self, key):
        self.bins[0].append(Packet(key, len(self.out)))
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
                while row:
                    packet = self._extreme(row, True)
                    for _ in range(min(3, len(row))):
                        packet.absorb(self._extreme(row, True))
                    self.bins[i].append(packet)
        self._repair(i)

    def pop(self):
        if self.best[0] is None:
            return None
        packet, i, j = self.best[0]
        self.out.append(packet.handle)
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
        """Yield keys so the algorithm needs no dictionary on keys."""
        suffix = [None]
        for key in reversed(self.out):
            prev = suffix[-1]
            suffix.append(key if prev is None or prev < key else prev)
        for row in self.bins:
            for packet in row:
                cell = packet.first
                while cell is not None:
                    later = suffix[-1-cell.birth]
                    if later is not None and cell.key < later:
                        yield cell.key
                    cell = cell.link

    def audit(self):
        return set(self.flags())  # only for the reference graph driver
