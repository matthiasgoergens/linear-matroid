from itertools import combinations_with_replacement, product
from slot_transpose import schedule, NotLaminar


def check(n, jobs):
    sets = [{i for i,(a,b) in enumerate(jobs) if a <= t < b} for t in range(n)]
    lam = all(not (a & b) or a <= b or b <= a for a in sets for b in sets)
    feasible = None
    for cost in ([i%3 for i in range(n)], list(reversed(range(n))), list(range(n))):
        try:
            result = schedule(cost, jobs)
        except NotLaminar:
            assert not lam, (n,jobs)
            return
        except ValueError:
            result = None
        assert lam, (n,jobs)
        if feasible is None:
            feasible = [s for s in product(*(range(a,b) for a,b in jobs))
                        if len(set(s)) == len(jobs)]
        assert (result is None) == (not feasible), (n,jobs,result)
        if feasible:
            assert tuple(result) in feasible
            assert sum(cost[x] for x in result) == min(sum(cost[x] for x in s) for s in feasible)


if __name__ == '__main__':
    count = 0
    for n in range(6):
        windows = [(a,b) for a in range(n) for b in range(a+1,n+1)]
        for m in range(n+2):
            for jobs in combinations_with_replacement(windows,m):
                check(n, jobs)
                count += 1
    print(count, 'instances passed')
