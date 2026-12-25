"""Exhaust common windows and outside bases without enumerating real orders."""
from random import Random
from itertools import combinations
from check_batch_repair import vamos
from check_boundary import greedy


def check(n, rank):
    masks = range(1 << n)
    bits = [1 << i for i in range(n)]
    r = [rank({i for i in range(n) if s >> i & 1}) for s in masks]
    bases = [s for s in masks if s.bit_count() == r[s] == r[-1]]
    bs = set(bases)
    checks = max_pairs = 0
    for before in masks:
        end = (1 << n)-1
        while end != before:
            window = [x for x in bits if x & (end ^ before)]
            pairs = [(x,y) for x in window for y in window if x < y
                     and r[before | x | y] == r[before]+1
                     and r[end ^ x ^ y] == r[end]-1
                     and r[end ^ x] == r[end ^ y] == r[end]]
            assert len(set(z for pair in pairs for z in pair)) == 2*len(pairs)
            max_pairs = max(max_pairs,len(pairs))
            if pairs:
                for b in bases:
                    if (b & before).bit_count() != r[before] or (b & end).bit_count() != r[end]:
                        continue
                    assert all(bool(b & x) != bool(b & y) for x,y in pairs)
                    oriented = [(x,y) if b & x else (y,x) for x,y in pairs]
                    for g in bases:
                        size = (b & ~g).bit_count()+1
                        # Reversing more pairs than this distance must
                        # make the precedence constraints cyclic.
                        for rev in combinations(oriented, size):
                            left = [(x,y) for x,y in rev if g & x and not g & y]
                            while left:
                                sources = {y for _,y in left
                                           if all((g ^ x ^ y) not in bs for x,_ in left)}
                                if not sources:
                                    break
                                left = [(x,y) for x,y in left if y not in sources]
                            assert left
                        checks += 1
            end = (((end ^ before)-1) & ~before) | before
    return checks, max_pairs


if __name__ == '__main__':
    rng = Random(29)
    results = [check(8, vamos)]
    for cols in [[1,1,2,2,4,4,8,8]] + [[rng.randrange(16) for _ in range(7)] for _ in range(12)]:
        results.append(check(len(cols), lambda s: len(greedy(cols, (), s))))
    print(sum(x for x,_ in results), 'window and basis checks, up to',
          max(k for _,k in results), 'simultaneous pairs')
