"""Small exact matching checks of the port construction in CALIBRATED_BRIDGE.md."""
from itertools import permutations, product
from math import comb


def matching(rows):
    owner = {}

    def place(i, seen):
        for slot in rows[i]:
            if slot in seen:
                continue
            seen.add(slot)
            if slot not in owner or place(owner[slot], seen):
                owner[slot] = i
                return True
        return False

    return sum(place(i, set()) for i in range(len(rows)))


def ranks(m, a, z, s, enlarged):
    # Slot 0 is private to the pair and the last bin. Slot 1 is the port.
    out = []
    for port in (0, 1):
        rows = [range(2-port, i+2) for i, count in enumerate(a, 1)
                for _ in range(count)]
        rows += [list(range(2-port, m+1)) + ([0] if enlarged else [])]*z
        rows += [range(1+port)]*s
        out.append(matching(rows))
    return tuple(out)


def local(m):
    checked = 0
    for a in product(*([range(3)]*(m-2)+[range(2)])):
        q, l = ranks(m, a, 0, 0, False)
        for z, s in product(range(3), repeat=2):
            lo, hi = ranks(m, a, z, s, True)
            assert lo == min(m, q+min(s, 1)+z)
            assert hi == min(m+1, (q+2 if s == 2 else l+s)+z)
            if (not s and not z) or (s and a[0] == 2):
                assert (lo, hi) == tuple(r+min(1, s) for r in ranks(m, a, z, 0, False))
            checked += 1
    return checked


def scan(m, parent, order, branch):
    n = len(parent)
    target = set()
    basis = {}
    for i in order:
        v = parent[i]
        while v and v.bit_length() in basis:
            v ^= basis[v.bit_length()]
        if v:
            basis[v.bit_length()] = v
            target.add(i)

    # Construct each local prefix using the matching oracle. A parent
    # sees an index precisely when the two matching ranks differ.
    a = [[0]*(m-1) for _ in parent]
    z, s = [0]*n, [0]*n
    H = [(i, j) for i in range(n) for j in range(1, m)]
    J = [(i, j) for i in range(n) for j in [*range(1, m-1), m, m]]
    X = [(i, 'x') for i in order]
    Y = [(i, 'y') for i in range(n)]
    events = Y+X+H+J if branch else J+X+Y+H
    old = 0
    for step, (i, label) in enumerate(events):
        if label == m:
            z[i] += 1
        elif isinstance(label, int):
            a[i][label-1] += 1
        else:
            s[i] += 1
        dims = [ranks(m, a[j], z[j], s[j], True) for j in range(n)]
        span = {0}
        for j, (lo, hi) in enumerate(dims):
            if hi > lo:
                span |= {x ^ parent[j] for x in span}
        new = sum(lo for lo, _ in dims)+len(span).bit_length()-1
        expect = (i in target if label == 'x' else
                  branch if label == 'y' else
                  step < len(Y+X+H) if branch else step < len(J))
        assert new == old + int(expect)
        old = new


if __name__ == '__main__':
    assert 16*comb(64, 32) > 3*2**63
    count = sum(local(m) for m in range(3, 9))
    cases = 0
    for parent in ([1, 2, 2, 3], [1, 2, 1, 2], [1, 1, 1, 1]):
        for order in permutations(range(len(parent))):
            for branch in (False, True):
                scan(4, parent, order, branch)
                cases += 1
    print(count, 'local rank checks and', cases, 'global scans passed')
