"""Check the two passes against unrestricted greedy, including dependent rows."""
from collections import Counter
from itertools import combinations, permutations, product
from random import Random
from check_batch_repair import scan, vamos
from check_circuit_birth import binary
from predecessor_forest import compress

rng = Random(683)
counts = Counter()


def check(rank, rows, order, pred, required=False):
    key = {x:i for i,x in enumerate(order)}
    assert all(key[y] < key[x] for x in pred for y in pred[x])
    data = {}
    ans = compress(rank, rows, pred, lambda x,y: key[x] < key[y], rng, data)
    if ans is None:
        assert not required
        counts['no support'] += 1
        return
    truth = scan(rank, set(), order)
    assert truth <= ans and len(ans) <= len(rows), (rows, order, pred, ans, truth)
    counts['ok'] += 1
    counts['surplus'] += bool(ans-truth)
    counts['rerouted'] += bool(set(data['second'])-data['first'])
    counts['nonrow needed'] += any(
        all(rank(D|set(t)|{x}) > rank(D|set(t)) for t in combinations(rows,2))
        for x in pred.keys()-rows for D in [pred[x] & rows]) if len(rows)>=2 else 0


def main():
    # All 4-label binary rank-at-most-two presentations, row sets and
    # subgraphs of one fixed order. Varying presentations covers relabelling.
    E = set(range(4))
    pairs = list(combinations(range(4),2))
    for cols in product(range(4),repeat=4):
        r = binary(cols)
        for size in range(2,5):
            for row in combinations(E,size):
                B = set(row)
                if r(B) < r(E):
                    continue
                for mask in range(64):
                    D = {x:set() for x in E}
                    for i,(a,b) in enumerate(pairs):
                        if mask>>i & 1:
                            D[b].add(a)
                    check(r,B,list(range(4)),D,True)
    # Two independent non-row labels with the same endpoints can both win.
    for o in permutations(range(4)):
        check(lambda s:min(2,len(s)),{0,1},o,{x:set() for x in o},True)
    for _ in range(4500):
        o = rng.sample(range(8),8)
        B = set(rng.sample(range(8),rng.randrange(4,7)))
        D = {x:{y for y in o[:i] if rng.randrange(2)} for i,x in enumerate(o)}
        check(vamos,B,o,D)
    for _ in range(2000):
        m = rng.randrange(3,11)
        B = set(range(m))
        cols = [1<<i for i in range(m)]
        D = {x:set() for x in B}
        for x in range(m,3*m):
            D[x] = set(rng.sample(range(x),rng.randrange(min(x,4))))
            v = 0
            for y in D[x]:
                v ^= cols[y]
            for b in rng.sample(range(m),rng.randrange(3)):
                v ^= cols[b]
            cols.append(v)
        check(binary(cols),B,list(range(3*m)),D,True)
    print(counts)
    # Each of six pairs has a successor supported on all four rows.
    # All choices of an old reference basis fail the rows-only test.
    cols = [1,2,4,8,3,5,6,9,10,12] + [15]*6
    r = binary(cols)
    D = {x:({x-6} if x>=10 else set()) for x in range(16)}
    for t in combinations(range(16),4):
        B = set(t)
        if r(B)==4:
            assert any(sum(r((B-{b}) | {x})==4 for b in B-D[x])>2
                       for x in D.keys()-B)
    for _ in range(100):
        order = rng.sample(range(16),16)
        for x in range(10,16):
            i,j = order.index(x),order.index(x-6)
            if i<j:
                order[i],order[j] = order[j],order[i]
        check(r,set(range(4)),order,D,True)
    print('All old bases excluded, 100 extensions checked')


if __name__ == '__main__':
    main()
