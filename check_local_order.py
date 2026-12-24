"""Check two endpoint solves against independent greedy on binary examples."""
from functools import lru_cache
from itertools import permutations
from random import Random
from check_boundary import greedy
from local_order import local_basis


def check(cols, blocks, orders):
    ground = frozenset(range(len(cols)))

    @lru_cache(4096)
    def rank(s):
        return len(greedy(cols, (), s))

    for order in orders:
        pos = {x: i for i, x in enumerate(order)}
        result, costs, final, widths = local_basis(rank, blocks, lambda x,y: pos[x] < pos[y])
        assert result == greedy(cols, (), order)
        assert widths == [rank(frozenset(b))+rank(ground.difference(b))-rank(ground)
                          for b in blocks]
    return sum(costs), final


if __name__ == '__main__':
    rng = Random(211)
    for _ in range(12):
        cols = [rng.randrange(8) for _ in range(6)]
        blocks = [[], [], []]
        for i in range(6):
            rng.choice(blocks).append(i)
        check(cols, blocks, permutations(range(6)))
    for n in [8, 20, 50]:
        for _ in range(30):
            labels = list(range(n))
            rng.shuffle(labels)
            parts = rng.randrange(1, 6)
            check([rng.getrandbits(n//2) for _ in labels],
                  [labels[j::parts] for j in range(parts)],
                  (rng.sample(labels, n) for _ in range(4)))
    print('9000 binary instances passed')
    for m in [16, 32, 64, 128]:
        cycle = [1 << i for i in range(m-1)] + [(1 << (m-1))-1]
        cols = [x for x in cycle for _ in range(2)]
        pairs = [[i, i+1] for i in range(0, 2*m, 2)]
        cost = check(cols, pairs, [range(2*m)])
        assert cost == (m, m-1)
        wrong = check(cols, [range(0,2*m,2),range(1,2*m,2)], [range(2*m)])
        print(2*m, 'labels, paired', cost, 'separated', wrong)
