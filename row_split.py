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
