"""Reference reductions for the union of two-row projections.
Inputs are small. Direct scans stand in for shared set minima.
"""
from itertools import combinations


def refine(rows, order):
    """Rows are maps from column labels to arbitrary hashable values."""
    classes = [list(rows)]
    out = set()
    for x in order:
        new = []
        for cell in classes:
            parts = {}
            for row in cell:
                parts.setdefault(row[x], []).append(row)
            if len(parts) > 1:
                out.add(x)
            new.extend(parts.values())
        classes = new
    return out


def projected(rank, basis, order):
    """Only the first-nomination stage and refine see the order."""
    groups = {}
    r = len(basis)
    for b in basis:
        for w in order:
            if rank((basis-{b}) | {w}) == r:
                groups.setdefault(w, []).append(b)
                break
    rows = []
    tag = object()
    for w, cell in groups.items():
        for b in cell:
            # Class of rows parallel to b over all dual basis columns
            # other than the common first nominee and the probe.
            rows.append({x: (w, frozenset(j for j in cell if j == b or
                                          rank((basis-{b,j}) | {w,x}) < r))
                         for x in order} | {tag: w})
    return set(groups) | (refine(rows, [tag, *order]) - {tag})


def padded(rows, columns):
    """Integer matrix for [I|A]. Return A, early and late sentinel columns.
    Values must be distinct integers per symbol within each column.
    The construction works over GF(2) for binary input.
    """
    r, m = len(rows), len(columns)
    if not r:
        raise ValueError("at least one row is required")
    # Each extra row gets a distinct early code. Basis vectors for
    # code coordinates, followed by m extra distinct non-unit vectors.
    k = 1
    while (1 << k)-1-k < m:
        k += 1
    codes = [1 << i for i in range(k)]
    codes += [x for x in range(1, 1 << k) if x.bit_count() > 1][:m]
    mat = [[1]+[0]*k+[row[c] for c in columns]+[int(i == j) for j in range(1, r)]
           for i, row in enumerate(rows)]
    for j, code in enumerate(codes):
        mat.append([0]+[(code >> i) & 1 for i in range(k)]
                   +[int(j == k+i) for i in range(m)]+[0]*(r-1))
    return mat, list(range(k+1)), list(range(k+1+m, len(mat)))


def direct_pairs(mat, order, p):
    """Greedy on all singletons and pairs by rank-one and determinant tests."""
    out = set()
    for i, j in combinations(range(len(mat)), 2):
        w = next((x for x in order if mat[i][x] or mat[j][x]), None)
        if w is None:
            continue
        out.add(w)
        for x in order:
            if (mat[i][w]*mat[j][x] - mat[j][w]*mat[i][x]) % p:
                out.add(x)
                break
    return out


def split_solver(rows, columns, least, greatest, background=None):
    """Find the splitting columns using shared minima and maximum scans.

    least takes a list of nonempty sets and returns their minima in order.
    greatest takes one nonempty set. The dimension calculation is free
    structural work in the comparison model.
    """
    from functools import lru_cache

    columns = tuple(columns)

    def fibres(cell, x):
        by_value = {}
        for i in cell:
            by_value.setdefault(rows[i][x], []).append(i)
        return [tuple(group) for group in by_value.values()]

    @lru_cache(None)
    def dimension(cell):
        best = 0
        for x in columns:
            parts = fibres(cell, x)
            if len(parts) > 1:
                best = max(best, 1+sorted(map(dimension, parts))[-2])
        return best

    def default(cell, x):
        return rows[max(fibres(cell, x), key=dimension)[0]][x]

    cells = [tuple(range(len(rows)))] if rows else []
    depth = dimension(cells[0]) if cells else 0
    answer = set()
    rounds = 0
    while cells:
        batch = []
        jobs = []
        for cell in cells:
            if dimension(cell) == 0:
                if background is not None:
                    answer.update(background_reports(background(cell), dict.fromkeys(cell), greatest))
                continue
            base = {x: default(cell, x) for x in columns}
            active = []
            for i in cell:
                diff = {x for x in columns if rows[i][x] != base[x]}
                if diff:
                    active.append(i)
                    batch.append(diff)
            jobs.append((cell, active))
        if not batch:
            break
        rounds += 1
        replies = iter(least(batch))
        cells = []
        for cell, active in jobs:
            keys = dict.fromkeys(cell)
            groups = {}
            symbols = {}
            for i in active:
                w = next(replies)
                v = rows[i][w]
                keys[i] = (w, v)
                groups.setdefault((w, v), []).append(i)
                symbols.setdefault(w, set()).add(v)
            chosen = set(symbols)
            if len(active) == len(cell):
                last = greatest(chosen)
                if len(symbols[last]) == 1:
                    chosen.remove(last)
            if background is not None:
                chosen = background_reports(background(cell), keys, greatest)
            answer.update(chosen)
            cells.extend(tuple(g) for g in groups.values() if len(g) > 1)
    return answer, depth, rounds


def background_reports(tree, keys, greatest):
    """Compute reports for one cell against a fixed background trie.

    Nodes are (column, left, right), leaves are row indices. None means
    infinity for a tie of identical rows or a missing nomination. A key
    is either None or the pair (nominated column, actual symbol).
    """
    answer = set()
    def later(a, b):
        if a is None or b is None:
            return None
        return a if a == b else greatest({a, b})

    def earlier(a, b):
        return b if later(a, b) == a else a

    def top(entries):
        out = []
        for key, t in entries:
            if any(key == k and later(t, v) == v for k, v in out):
                continue
            out = [(k, v) for k, v in out if k != key]
            pos = next((i for i, (_, v) in enumerate(out) if later(t, v) == t), len(out))
            out.insert(pos, (key, t))
            del out[2:]
        return out

    def cap(entries, t):
        return [(k, earlier(v, t)) for k, v in entries]

    saved = {}
    def upward(node):
        if isinstance(node, int):
            key = keys[node]
            return [(key, None if key is None else key[0])]
        t, left, right = node
        a, b = upward(left), upward(right)
        if t is not None and later(t, a[0][1]) != t and later(t, b[0][1]) != t:
            answer.add(t)
        saved[id(node)] = a, b
        return top(a+b)

    def downward(node, incoming):
        if isinstance(node, int):
            key = keys[node]
            if key is not None:
                x = key[0]
                if any(k != key and later(x, t) == t for k, t in incoming):
                    answer.add(x)
            return
        t, left, right = node
        a, b = saved[id(node)]
        downward(left, top(incoming+cap(b, t)))
        downward(right, top(incoming+cap(a, t)))

    upward(tree)
    downward(tree, [])
    return answer


def ordered_tree(rows, early_basis):
    """A binary difference tree on a subset of rows, no weight queries."""
    def build(cell):
        if len(cell) == 1:
            return cell[0]
        for x in early_basis:
            first = rows[cell[0]][x]
            left = tuple(i for i in cell if rows[i][x] == first)
            if len(left) < len(cell):
                right = tuple(i for i in cell if rows[i][x] != first)
                return x, build(left), build(right)
        k = len(cell)//2
        return None, build(cell[:k]), build(cell[k:])
    return build
