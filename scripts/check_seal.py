"""Small exhaustive menus, forest decoding, and the actual comparison stage."""
from itertools import permutations, combinations
from random import Random
from check_boundary import greedy
from check_batch_repair import scan, vamos
from check_price_chain import solve


def parts(V, es):
    root = {x: x for x in V}
    keep = []
    for x, y in es:
        if x in V and y in V and root[x] != root[y]:
            a, b = root[x], root[y]
            root = {z: a if v == b else v for z,v in root.items()}
            keep.append((x,y))
    return [set(x for x in V if root[x] == a) for a in sorted(set(root.values()))], keep


def plan(order, rank, a, decoders):
    E = set(order)
    B = scan(rank, set(), order)
    es = [(x,y) for x in sorted(B) for y in sorted(E-B) if rank(B-{x}|{y}) == len(B)]
    active, blocks, triggers = B.copy(), [], []
    for y in order:
        if y in B:
            continue
        active.add(y)
        group, = [U for U in parts(active, es)[0] if y in U]
        if len(group) > a:
            blocks.append(group)
            triggers.append(y)
            active -= group
    blocks.extend(parts(active, es)[0])
    forest = sum((parts(U, es)[1] for U in blocks), [])
    deg = tuple(sum(x in edge for edge in forest) for x in sorted(E))
    key = tuple(sorted(B)), deg
    if key not in decoders:
        # Check every forest with this degree vector. Reuse the decoded
        # vertex sets, independently of their actual order.
        answer = None
        for f in combinations(es, len(forest)):
            if tuple(sum(x in e for e in f) for x in sorted(E)) != deg:
                continue
            comps, keep = parts(E, f)
            if len(keep) == len(f):
                assert answer is None or answer == comps
                answer = comps
        assert answer
        decoders[key] = answer
    decoded = decoders[key]
    assert all(U in decoded for U in blocks)
    assert len(decoded) == len(blocks)
    assert len(triggers)*(a+1) <= len(E)
    inside = {x: U for U in decoded for x in U}
    cross = [(x,y) for x,y in es if inside[x] != inside[y]]
    p = [len(E)]*len(E)
    for t in triggers:
        for x in inside[t] & B:
            p[x] = order.index(t)+1
    for y in E-B:
        p[y] = max((p[x] for x,z in cross if z == y), default=0)
    assert all(order.index(x) < p[x] <= p[y] <= order.index(y) for x,y in cross)
    index = {x: i for i,U in enumerate(blocks) for x in U}
    assert all(index[x] < index[y] for x,y in cross)
    live = E-set(triggers)
    children = []
    for U in decoded:
        children.extend(parts(U & live, es)[0])
    assert all(len(U) <= a for U in children)
    return (tuple(p), cross), (B, blocks, triggers, children, cross)


def experiment(rank, n, a, rng):
    ground = set(range(n))
    decoders, table, options = {}, {}, {}
    for order in permutations(range(n)):
        table[order], opt = plan(order,rank,a,decoders)
        B, blocks, triggers, _, _ = opt
        key = tuple(sorted(B)), tuple(sorted(tuple(sorted(U)) for U in blocks)), tuple(triggers)
        options.setdefault(key, opt)
    options = list(options.values())
    different = changes = 0
    for order in rng.sample(list(table), 80):
        truth = scan(rank, set(), order)

        def audit(known, bad):
            nonlocal different, changes
            for d in range(len(bad)+1):
                for z in combinations(ground,d):
                    for A, blocks, trig, children, cross in options:
                        if any(x not in z and y not in z and (x,y) not in known for x,y in cross):
                            continue
                        different += A != truth
                        def project(V):
                            return scan(rank, A-V, [x for x in order if x in V])
                        full = set().union(*(project(V) for V in blocks))
                        guess = set().union(*(project(V) for V in children))
                        assert rank(guess) == rank(full) == len(truth)
                        # Ordinary greedy in block order, with triggers last locally.
                        grouped = [x for V in blocks for flag in (False, True)
                                   for x in order if x in V and (x in trig) == flag]
                        assert scan(rank, set(), grouped) == guess
                        assert len(guess) == len(full) == len(truth)
                        assert len(truth-full) <= d
                        assert len(full-guess) <= len(trig)
                        assert len(truth-guess) <= d + len(trig)
                        changes += guess != truth
                        return
            raise AssertionError('missing witness')

        solve(order, table, rng.sample(range(n), n), rng.choice([1,2,4]), audit)
    print(n, a, len(table), 'orders', len(options), 'plans', different,
          'different bases', changes, 'nonexact predictions')


if __name__ == '__main__':
    rng = Random(9939)
    for cols in ([1,2,4,3,5,7], [1,2,3,4,8,12], [1,1,2,2,3,0], None):
        n = len(cols) if cols else 8
        rank = (lambda s: len(greedy(cols, (), s))) if cols else vamos
        for a in (1,2,3):
            experiment(rank,n,a,rng)
