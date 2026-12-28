"""Check the induced matching charge and its cross-cutoff cycle bound."""
from itertools import permutations, combinations, product
from check_leakage_rate import binary


def subsets(items):
    for size in range(len(items)+1):
        yield from combinations(items, size)


def check(rank):
    n = 4
    names = range(n)
    orders = list(permutations(names))
    before = {q: {(i,j) for i,j in permutations(names,2) if q.index(i)<q.index(j)}
              for q in orders}

    def greedy(q):
        b = 0
        for x in q:
            if rank[b | 1<<x] > rank[b]:
                b |= 1<<x
        return b

    answers = {q: greedy(q) for q in orders}
    # Each extension class of full orders describes one partial order.
    classes = {tuple(q for q in orders if set(e) <= before[q])
               for p in orders for e in subsets(tuple(before[p]))}
    tested = stronger = nonlocal_gain = 0
    for synthetic in orders:
        cost = {q: sum(i for i,x in enumerate(synthetic) if answers[q] >> x & 1)
                for q in orders}
        levels = []
        for j in range(1,n):
            low = sum(1<<x for x in synthetic[:j])
            edges = {(x,y) for x in synthetic[:j] for y in synthetic[j:]
                     if rank[low | 1<<y] == rank[low] and
                     rank[(low ^ 1<<x) | 1<<y] > rank[low ^ 1<<x]}
            matchings = [set(m) for m in subsets(tuple(edges)) if
                         all((x,v) not in edges for (x,y),(u,v) in permutations(m,2))]
            assert matchings
            def charge(relation):
                return max(sum((y,x) in relation for x,y in m) for m in matchings)
            bills = {q: charge(before[q]) for q in orders}
            for q in orders:
                assert bills[q] <= rank[low] - (low & answers[q]).bit_count()
            levels.append((matchings,bills))
        for qs in classes:
            direct = set.intersection(*(before[q] for q in qs))
            direct_bill = sum(max(sum((y,x) in direct for x,y in m) for m in ms)
                              for ms,_ in levels)
            local = sum(min(b[q] for q in qs) for _,b in levels)
            global_bill = min(sum(b[q] for _,b in levels) for q in qs)
            assert direct_bill <= local <= global_bill <= min(cost[q] for q in qs)-cost[synthetic]
            stronger += global_bill > direct_bill
            nonlocal_gain += global_bill > local
            tested += 1
    return tested, stronger, nonlocal_gain


if __name__ == '__main__':
    tables = {tuple(binary(c)) for c in product(range(4), repeat=4)}
    tables.add(tuple(min(i.bit_count(),2) for i in range(16)))
    results = list(map(check, tables))
    print(len(tables), 'tables. Tests, strict vs direct, strict vs separate cuts:',
          *map(sum,zip(*results)))
