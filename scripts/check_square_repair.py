"""Shared sample repair. Direct rank tests stand in for set extrema."""
from itertools import product
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy


def repair(rank, order, rows, samples, report=None):
    e = set(order)
    outside = e - rows
    truth = scan(rank, set(), order)
    if not samples or not e:
        return truth
    s, t = samples[0] & rows, samples[0] & outside
    sizes, errors, grounds = [], [], []

    def solve(a, b, fixed, live):
        # Ground of the corner is a | b. Rows outside a are contracted.
        full = scan(rank, rows-a, [x for x in order if x in a|b])
        assert fixed <= full <= fixed|live
        assert not fixed & live and fixed|live <= a|b
        c = (rows-a)|fixed
        sub = lambda w: rank(c|w)-rank(c)
        pred = live & rows
        ans = repair(sub, [x for x in order if x in live], pred, samples[1:])
        grounds.append(live)
        sizes.append(len(live))
        errors.append((len(ans-pred), len(pred-ans)))
        assert ans|fixed == full
        return ans|fixed

    def keep(r, seq, tested, basis):
        prefix, result = set(), set()
        for x in seq:
            if x in tested and r(prefix|{x}) > r(prefix):
                result.add(x)
            if x in basis:
                prefix.add(x)
        return result

    def row_filter(b, f):
        ground = rows|b
        dual = lambda z: len(z)+rank(ground-z)-rank(ground)
        return keep(dual, reversed(order), rows, (s|b)-f)

    def out_filter(a, f):
        return keep(lambda z: rank((rows-a)|z), order, outside, f)

    f = solve(s,t,set(),s|t)
    v, u = row_filter(t,f), out_filter(s,f)
    g = solve(rows,t,(rows-v)|(f&t),v|(t-f))
    h = solve(s,outside,set(),(s&f)|u)
    w, z = row_filter(outside,h), out_filter(rows,g)
    result = solve(rows,outside,(rows-w)|(h&outside),(w&g)|(z-h))
    assert (sum(sizes)+len(f&t)+len(s-f)+len(rows-g)+len(h&outside)
            == 2*len(s|t)+sum(map(len,(v,u,w,z))))
    assert sum(x for x,y in errors) == len(truth-rows)+len(g-rows) <= 2*len(truth-rows)
    assert sum(y for x,y in errors) == len(rows-truth)+len(s-h) <= 2*len(rows-truth)
    if report is not None:
        report(grounds, errors, (v,u,w,z))
    return result


if __name__ == '__main__':
    rng = Random(593)
    for i in range(1000):
        n = 8 if i%2 else rng.randint(1,16)
        cols = [rng.getrandbits(n//2) for _ in range(n)]
        rank = vamos if i%2 else lambda s: len(greedy(cols, (), s))
        order = rng.sample(range(n),n)
        pick = lambda: {x for x in order if rng.randrange(2)}
        repair(rank,order,pick(),[pick() for _ in range(3)])
    order = list(range(6))
    for cols in [[0,1,2,3,1,4], [1,1,1,1,1,1]]:
        for flags in product(range(4),repeat=len(order)):
            b,s = [{x for x in order if flags[x]&bit} for bit in (1,2)]
            repair(lambda a: len(greedy(cols, (), a)),order,b,[s])
    print("1000 recursive binary/Vamos cases and 8192 exhaustive prediction/sample cases passed")
