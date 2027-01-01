"""Check prefix ranks, crossing votes and bucket forecasts on all cuts."""
from check_tail_votes import coloured
from check_fractional_probes import check
from check_stable_probes import larger


def test(m, low, high, stats, d=3):
    bases = coloured(m, low, high, d)
    X = (1 << d)-1
    prefix = [((1 << i)-1) << d for i in range(m+1)]
    grid = [[max(sum(i < (r, b)[c] for i, c in basis) for basis in bases)
             for b in range(m+1)] for r in range(m+1)]
    dots = [(i,j) for i in range(m) for j in range(m)
            if grid[i+1][j]+grid[i][j+1] > grid[i][j]+grid[i+1][j+1]]
    assert sorted(i for i,j in dots) == sorted(j for i,j in dots) == list(range(m))
    stats['tables'] += 1
    for cuts in range(1 << (m-1)):
        ends = [0]+[i for i in range(1,m) if cuts >> (i-1) & 1]+[m]
        groups = list(zip(ends, ends[1:]))
        group = [a for a,b in groups for _ in range(a,b)]
        through = sum(group[i] < group[j] for i,j in dots)
        cost = [grid[i][i]-i-(grid[group_end][group_start]-group_end)
                for group_start,group_end in groups for i in range(group_start,group_end)]
        for red_first in (True, False):
            for basis, witnesses in bases.items():
                def hits(r,b):
                    return sum(i < (r,b)[c] for i,c in basis)
                if any(hits(i,i) != grid[i][i] for i in ends):
                    continue
                if red_first:
                    if any(hits(b,a) != grid[b][a] for a,b in groups):
                        continue
                    for i in range(m):
                        for k in (0,1):
                            assert 0 <= grid[i+k][i]-hits(i+k,i) <= cost[i]
                    stats['forecasts'] += 1
                else:
                    if any(hits(a,b) != grid[a][b] for a,b in groups):
                        continue
                    assert sum(c == 0 for _,c in basis) == through
                    for j,f,h in witnesses:
                        for z in range(d):
                            x = 1 << z
                            if not j & x:
                                continue
                            end = next(b for a,b in groups if high[(X ^ j) | prefix[b] | x]
                                       == high[(X ^ j) | prefix[b]])
                            assert end < m
                            assert low[j | prefix[end]] > low[(j ^ x) | prefix[end]]
                            stats['boundary probes'] += 1
        stats['partitions'] += 1


if __name__ == '__main__':
    check(test)
    larger(test)
