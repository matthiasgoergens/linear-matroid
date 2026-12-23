"""Soft-heap-free online sync heap. See ../SYNC.md for the proofs.

Only observations force buffered work. A run of n operations with d silent
deletions and k observations costs O(n + d log(1+k)) comparisons overall.
An individual observation can take linear time. Python 3.10 or later.
"""
if __package__:
    from .shy import _Key, evaluate, survivors
else:
    from shy import _Key, evaluate, survivors


class _Node:
    __slots__ = ("key", "children", "removed")

    def __init__(self, key):
        self.key = key
        self.children = []  # Indexed by rank, lowest first.
        self.removed = False


def _least(nodes, count):
    """Keep count minima in arbitrary order via an offline maximum deletion."""
    if len(nodes) <= count:
        return nodes
    # Reverse the whole strict order, including the original occurrence index.
    mask = survivors([node.key.flip() for node in nodes],
                     [True] * count + [False] * (len(nodes) - count))
    return [node for node, keep in zip(nodes, mask) if keep]


class _Forest:
    """A binomial forest with no decrease-key or handles."""

    def __init__(self):
        self.roots = []
        self.minimum = None

    def _add_tree(self, node):
        if self.minimum is None or node.key < self.minimum:
            self.minimum = node.key
        rank = len(node.children)
        while rank < len(self.roots) and self.roots[rank] is not None:
            other = self.roots[rank]
            self.roots[rank] = None
            if other.key < node.key:
                node, other = other, node
            node.children.append(other)
            rank += 1
        # Rebuilding may encounter a high-rank subtree first.
        while rank >= len(self.roots):
            self.roots.append(None)
        self.roots[rank] = node

    def insert(self, key):
        self._add_tree(_Node(key))

    def take(self, count):
        """Extract the count least keys. Caller guarantees enough items."""
        if not count:
            return []

        # After each round, kept is the bottom count among all higher
        # ranks and this rank. No hidden child can beat a discarded parent.
        kept = []
        for rank in reversed(range(len(self.roots))):
            candidates = kept + [node.children[rank] for node in kept]
            if self.roots[rank] is not None:
                candidates.append(self.roots[rank])
            kept = _least(candidates, count)
        assert len(kept) == count
        for node in kept:
            node.removed = True

        # The marked set is ancestor-closed. Rebuild from exactly the
        # intact subtrees on its boundary, without scanning their interiors.
        old_roots = self.roots
        self.roots = []
        self.minimum = None
        for node in old_roots:
            if node is not None and not node.removed:
                self._add_tree(node)
        for node in kept:
            for child in node.children:
                if not child.removed:
                    self._add_tree(child)
        return [node.key for node in kept]


class SyncHeap:
    """Silent delete-min, with find-min and unordered deletion reports.

    Inserted objects support a consistent strict ordering via <. Equal
    priorities leave in insertion order. None is reserved for an empty
    find_min. No insert, delete_min or len call compares priorities.
    """

    def __init__(self):
        self._size = 0
        self._serial = 0
        self._forest = _Forest()
        self._buffer = []
        self._pops = 0
        self._pending = []

    def __len__(self):
        return self._size

    def insert(self, value):
        if value is None:
            raise ValueError("None is reserved for empty observations")
        self._buffer.append(_Key(value, self._serial))
        self._serial += 1
        self._size += 1

    def delete_min(self):
        """Silently remove the minimum, ignoring an empty heap."""
        if self._size:
            self._buffer.append(None)
            self._pops += 1
            self._size -= 1

    def _sync(self):
        if not self._buffer:
            return
        if self._pops:
            # D and F are the losers and winners of the buffer from empty.
            # Earlier items may make more pops succeed than this local run.
            mask = evaluate(self._buffer)
            arrivals = (x for x in self._buffer if x is not None)
            later = []
            for key, keep in zip(arrivals, mask):
                if keep:
                    later.append(key)
                else:
                    self._forest.insert(key)
            removed = self._forest.take(self._pops)
            self._pending.extend(key.value for key in removed)
            self._pops = 0
        else:
            later = self._buffer
        for key in later:
            self._forest.insert(key)
        self._buffer = []

    def find_min(self):
        """Return the minimum or None. Preserve all pending reports."""
        self._sync()
        key = self._forest.minimum
        return None if key is None else key.value

    def reveal_deletions(self):
        """Report all successful deletions since the last reveal, unordered."""
        self._sync()
        result = self._pending
        self._pending = []
        return result
