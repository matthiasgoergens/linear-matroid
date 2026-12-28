"""Exhaust small bipartite graphs, legal slot orders and comb bounds.

This checks the mask decoder and capacity on each prefix edge. It does
not implement the chain learner or the recursive optimisation.
"""
from itertools import product, permutations
from collections import Counter

def check(n=3):
    stats = Counter()
    vertices = range(n)
    for bits in range(1 << (n*n)):
        adj = [{i for i in vertices if (bits >> (j*n+i)) & 1} for j in vertices]
        for slots in product(range(3), repeat=n):
            fresh = set(vertices)
            pairs = []
            for level in range(3):
                cols = [j for j in vertices if slots[j] == level]
                new = fresh.intersection(set().union(*(adj[j] for j in cols)))
                for j in cols[:]:
                    if new <= set().union(*(adj[z] for z in cols if z != j)):
                        cols.remove(j)
                for j in cols:
                    private = new - set().union(*(adj[z] for z in cols if z != j))
                    pairs.append((min(private), j))
                fresh -= new
            rows, cols = sorted(i for i, j in pairs), sorted(j for i, j in pairs)
            solutions = [list(zip(rows, js)) for js in permutations(cols)
                         if all(i in adj[j] for i, j in zip(rows, js))]
            assert solutions == [sorted(pairs)]
            # Rebuild the prescribed topological extension, then apply
            # the unary slot counts. No pair identities are transmitted.
            counts = Counter(slots[j] for _,j in pairs)
            choices = []
            for h, (_,j) in enumerate(pairs):
                left = dict(pairs[h:])
                options = sorted(z for r,z in left.items() if not (adj[z] & (left.keys()-{r})))
                choices.append(options.index(j))
            todo = dict(solutions[0])
            decoded = {}
            levels = [k for k in range(3) for _ in range(counts[k])]
            for idx,level in zip(choices,levels):
                minimal = sorted(z for r,z in todo.items() if not (adj[z] & (todo.keys()-{r})))
                hit = minimal[idx]
                decoded[hit] = level
                del todo[next(r for r,z in todo.items() if z == hit)]
            assert not todo
            for i in vertices:
                p = min((slots[j] for j in vertices if i in adj[j]), default=3)
                assert p == min((decoded[j] for j in decoded if i in adj[j]), default=3)
            stats['mask cases'] += 1

    # Endpoints get true slots a,b and public upper/lower bounds u,l.
    cases = [(a,b,u,l) for a,b,u,l in product(range(3), repeat=4) if a <= u <= l <= b]
    for edges in product(cases, repeat=n):
        order = sorted((z, role, i) for i,(_,_,u,l) in enumerate(edges)
                       for role,z in enumerate((u,l)))
        seen = [set() for _ in edges]
        for cut,(j,_,_) in enumerate(order[:-1], 1):
            used = set()
            for i,(a,b,u,l) in enumerate(edges):
                left = order.index((u,0,i)) < cut
                right = order.index((l,1,i)) >= cut
                assert left or right
                if not (left and right):
                    continue
                if a == b:
                    assert a == j
                    used.add(('private', i))
                else:
                    p = max(a+1,j)
                    assert a < p <= b and p in (j,j+1)
                    assert all(z <= p for z in seen[i])
                    seen[i].add(p)
                    used.add(('anchor', p))
            assert len(used) <= 2+sum(a == b == j for a,b,_,_ in edges)
        stats['comb cases'] += 1
    return stats

if __name__ == '__main__':
    print(check())
