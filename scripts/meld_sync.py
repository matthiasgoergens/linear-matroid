"""Comparison-model prototype for destructive melds. See MELD_SYNC.md."""
from itertools import count

from pathlib import Path
import sys

# Direct script execution puts scripts/ alone on the local import path.
if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from shy.sync_heap import _Forest, _Key, evaluate
from scripts.two_sided import Node, Solver


def _combine(a, b):
    if len(a.roots) < len(b.roots):
        a, b = b, a
    for tree in b.roots:
        if tree is not None:
            a._add_tree(tree)
    return a


class _Path:
    """One previous observation or a join of two paths, then fresh updates."""
    def __init__(self, base):
        self.base = base
        self.updates = []


def _fresh(t, pending):
    # Ordinary long operation streams need no recursive tree traversal.
    path = []
    u = t
    while len(u.children) == 1:
        path.append(None if u.lo else u.xs[0])
        u = u.children[0]
    if not u.children:
        path.extend(reversed(u.xs))
        path.reverse()
        flags = iter(evaluate(path))
        live = []
        for x in path:
            if x is not None:
                (live if next(flags) else pending).append(x)
        return live
    if not t.rejects:
        stack, live = [t], []
        while stack:
            u = stack.pop()
            live.extend(u.xs)
            stack.extend(u.children)
        return live
    labels = list(t.labels())
    keep = Solver({x: x for x in labels}).solve(Node((t,), hi=t.live))
    pending.extend(x for x in labels if x not in keep)
    return list(keep)


def _flush(root, pending):
    if isinstance(root, Node):
        forest = _Forest()
        for x in _fresh(root, pending):
            forest.insert(x)
        return forest

    stack = [(root, False)]
    results = []
    while stack:
        path, done = stack.pop()
        if isinstance(path.base, _Forest):
            forest = path.base
        elif not done:
            a, b = path.base
            stack.extend([(path, True), (b, False), (a, False)])
            continue
        else:
            forest = _combine(results.pop(), results.pop())
        ops = []
        pops = 0
        for t in path.updates:
            if t is None:
                pops += 1
                ops.append(None)
            else:
                ops.extend(_fresh(t, pending))
        keys = [x for x in ops if x is not None]
        keep = evaluate(ops)
        for x, survives in zip(keys, keep):
            if not survives:
                forest.insert(x)
        pending.extend(forest.take(pops))
        for x, survives in zip(keys, keep):
            if survives:
                forest.insert(x)
        results.append(forest)
    return results.pop()


class MeldSyncHeap:
    """Ties leave in global insertion order. None denotes an empty minimum."""
    _serial = count()

    def __init__(self):
        self._size = 0
        self._root = Node()
        self._pending = []

    def __len__(self):
        return self._size

    def insert(self, value):
        if value is None:
            raise ValueError("reserved empty minimum")
        x = _Key(value, next(self._serial))
        if isinstance(self._root, Node):
            self._root = Node((self._root,), (x,))
        else:
            self._root.updates.append(Node(xs=(x,)))
        self._size += 1

    def delete_min(self):
        if self._size:
            self._size -= 1
            if isinstance(self._root, Node):
                self._root = Node((self._root,), lo=1)
            else:
                self._root.updates.append(None)

    def meld(self, other):
        """Consume other, including its unreported deletions. Leave it empty."""
        if self is other:
            raise ValueError("meld needs disjoint heaps")
        a, b = self._root, other._root
        if isinstance(a, Node):
            a, b = b, a
        if isinstance(a, Node):
            self._root = Node((a, b))
        elif isinstance(b, Node):
            a.updates.append(b)
            self._root = a
        else:
            self._root = _Path((a, b))
        if other._pending:
            self._pending.append(other._pending)
        self._size += other._size
        other.__init__()

    def _sync(self):
        forest = _flush(self._root, self._pending)
        self._root = _Path(forest)
        return forest

    def find_min(self):
        x = self._sync().minimum
        return None if x is None else x.value

    def reveal_deletions(self):
        self._sync()
        deleted, self._pending = self._pending, []
        result, stack = [], [iter(deleted)]
        while stack:
            item = next(stack[-1], None)
            if item is None:
                stack.pop()
            elif isinstance(item, list):
                stack.append(iter(item))
            else:
                result.append(item.value)
        return result
