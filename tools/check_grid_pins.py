"""Check whole-address bounds on three-bucket binary grids, all pin pairs and omission/test pairs."""
from itertools import product
from check_core_thinning import ranks


def check_deletions(r, grid):
    # Each tuple (u,v) is the prefix before and after a bucket.
    full = grid[-1]
    def slices(mask):
        cuts = [0]+[x & mask for x in grid]
        return [sum(r[u | (v & y)]-r[u] for u,v in zip(cuts,cuts[1:]))
                for y in range(full+1)]
    old = slices(full)
    for kept in range(full+1):
        new = slices(kept)
        b = old[full]-old[kept]
        loss = old[full]-new[kept]
        assert 0 <= loss <= b <= (full ^ kept).bit_count()
        for y in range(full+1):
            assert 0 <= new[y]-old[y & kept] <= b-loss
            assert old[full]-old[y] <= new[kept]-new[y]+b


def check(r, grid):
    # density 1/2, tilt 1/8, objective scaled by 8
    n = 6
    sets = range(1 << n)
    size = int.bit_count
    f = [8*r[a]-3*size(a) for a in sets]
    decoded = []
    for d in sets:
        decoded.append(min((a for a in sets if a & d == d),key=lambda a:f[a]))
    slices = list(zip((0,)+grid,grid))
    # table keyed by one mask or union of two outputs
    nullity = [{a: r[v]-r[u | (v & a)] for a in sets} for u,v in slices]
    rows = []
    for pins in sets:
        answers = tuple(decoded[pins & v] for v in grid)
        early = 0
        cost = 0
        old = 0
        for (u,v),a in zip(slices,answers):
            assert old & a == old
            early += size((u ^ v) & old)
            cost += r[u | (v & old)] - r[u]
            old = a
        assert 8*cost <= 3*early
        late = sum(size((u ^ v) & ~a) for (u,v),a in zip(slices,answers))
        assert 3*late <= 8*sum(row[a] for row,a in zip(nullity,answers))
        rows.append(answers)
    for i,a in enumerate(rows):
        for b in rows[:i+1]:
            joint = tuple(x | y for x,y in zip(a,b))
            late = sum(size((u ^ v) & ~z) for (u,v),z in zip(slices,joint))
            assert 3*late <= n + 8*sum(row[z] for row,z in zip(nullity,joint))


if __name__ == "__main__":
    count = 0
    for basis in product(range(1,8),repeat=3):
        r = ranks((1,2,4)+basis)
        if r[56] == 3:
            for grid in ((3,15,63),(9,27,63),(1,41,63)):
                check_deletions(r,grid)
                check(r,grid)
                count += 1
    print(count, "binary grids, all pin pairs and omission/test pairs")
