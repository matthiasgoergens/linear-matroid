"""Check release before/after splitting, on the same free labels."""
from itertools import product
from random import Random
from check_batch_repair import scan, vamos
from check_boundary import greedy


def check(r, order, blocks, c, u):
    assert c <= u and sum(blocks, []) == order
    whole = scan(r, c, [x for x in order if x in u-c])
    local, prev = set(), set()
    dc, du = r(c), r(u)
    for block in blocks:
        a = set(block)
        local |= scan(r, prev | (c&a), [x for x in block if x in u-c])
        dc -= r(prev | (c&a)) - r(prev)
        du -= r(prev | (u&a)) - r(prev)
        prev |= a
    assert len(local-whole) <= dc and len(whole-local) <= du
    if len(blocks) == 2:
        a = set(blocks[0])
        w = c | (a & u)
        dw = r(w)+r(a)-r(w&a)-r(w|a)
        assert len(local-whole) == dc-dw and len(whole-local) == du-dw
        assert local-whole <= a and not (whole-local)&a


def check_all_tests(r, order, blocks, weights):
    """Clear denominators in the free-coin identity for every label."""
    total, free, pos, rankdiff = 0, 0, 0, 0
    for status in product(range(3),repeat=len(order)):
        c = {x for x in order if status[x] == 0}
        u = {x for x in order if status[x] != 2}
        mass = 1
        for j in status:
            mass *= weights[j]
        prev = set()
        for block in blocks:
            for x in block:
                cheaper = set(order[:order.index(x)])
                global_pre = (c-{x}) | (cheaper & u)
                local_pre = prev | (global_pre & set(block))
                a = r(global_pre|{x}) > r(global_pre)
                b = r(local_pre|{x}) > r(local_pre)
                pos += mass*a
                total += mass*(a != b)
                free += mass*((a != b) and x in u-c)
            prev |= set(block)
        rankdiff += mass*(r(u)-r(c))
    assert total*weights[1] == free*sum(weights)
    assert pos*weights[1] == rankdiff*sum(weights)


if __name__ == '__main__':
    rng = Random(96512)
    for i in range(2000):
        n = 8 if i%2 else rng.randint(3,25)
        cols = [rng.getrandbits(n//2) for _ in range(n)]
        r = vamos if i%2 else lambda s: len(greedy(cols, (), s))
        order = rng.sample(range(n),n)
        blocks = [[]]
        for x in order:
            if rng.randrange(3) == 0:
                blocks.append([])
            blocks[-1].append(x)
        c = {x for x in order if not rng.randrange(3)}
        u = c | {x for x in order if rng.randrange(2)}
        check(r,order,blocks,c,u)
    order = list(range(8))
    for status in product(range(3),repeat=8):
        c = {x for x in order if status[x] == 0}
        u = {x for x in order if status[x] != 2}
        for j in range(9):
            check(vamos,order,[order[:j],order[j:]],c,u)
    for weights in [(1,2,1),(0,1,2),(2,1,0)]:
        check_all_tests(vamos,order,[order[:3],order[3:5],order[5:]],weights)
    print("All-label test identities passed for three release laws")
    print("2000 multislice cases and 59049 Vamos releases/splits passed")
