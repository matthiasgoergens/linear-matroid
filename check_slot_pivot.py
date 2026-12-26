"""Exhaustively compare small windows with the minimum over all assignments."""
from itertools import combinations_with_replacement, product, permutations
from slot_pivot import schedule


def check(n, jobs, orders):
    valid = {s for s in product(*(range(a,b) for a,b in jobs)) if len(set(s)) == len(jobs)}
    for cost in orders:
        try:
            ans = tuple(schedule(cost,jobs))
        except AssertionError:
            print(n,jobs,cost)
            raise
        except ValueError as exc:
            assert str(exc) == "infeasible" and not valid, (jobs,cost,exc)
        else:
            assert ans in valid, (jobs,cost,ans)
            assert sum(cost[x] for x in ans) == min(sum(cost[x] for x in s) for s in valid)
    return len(orders)


if __name__ == '__main__':
    count = 0
    for n in range(1,6):
        windows = [(i,j) for i in range(n) for j in range(i+1,n+1)]
        orders = list(permutations(range(n))) if n <= 4 else [range(n),range(n-1,-1,-1),[1,0,2,0,1]]
        for m in range(1,n+1):
            for jobs in combinations_with_replacement(windows,m):
                if max(a for a,b in jobs) <= min(b for a,b in jobs):
                    count += check(n,jobs,orders)
    count += check(7, [(0,5),(1,4),(1,6),(2,5),(2,7),(3,6)], list(permutations(range(7))))
    print(count, 'checks passed')
