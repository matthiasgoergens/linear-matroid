from itertools import combinations_with_replacement, product
from slot_pair import schedule, split

if __name__ == '__main__':
    count = 0
    for n in range(3, 7):
        windows = [(i,j) for i in range(n) for j in range(i+1,n+1)]
        for m in range(2,min(n+2,6)):
            for jobs in combinations_with_replacement(windows,m):
                try:
                    _, a, b = split(n, jobs)
                except ValueError:
                    continue
                if not b:
                    continue
                feasible = [s for s in product(*(range(i,j) for i,j in jobs))
                            if len(set(s)) == m]
                for prices in ([i%3 for i in range(n)], list(range(n)),
                               list(reversed(range(n))), [abs(n-1-2*i) for i in range(n)]):
                    try:
                        result = schedule(prices,jobs)
                    except ValueError:
                        assert not feasible, (jobs,prices)
                    else:
                        assert tuple(result) in feasible
                        assert sum(prices[x] for x in result) == min(sum(prices[x] for x in s)
                                                                    for s in feasible)
                    count += 1
    print(count, 'checks passed')
