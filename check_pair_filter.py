"""Every binary unit triangular matrix of size four, every interleaving
and outsider order with the sample in flag order."""
from itertools import combinations, permutations
from check_boundary import greedy


def check(m):
    s = tuple(range(m))
    t = tuple(range(m, 2*m))
    count = 0
    for mask in range(1 << (m*(m-1)//2)):
        identity = [1 << i for i in s]
        columns = identity + [b | ((mask >> (i*(i-1)//2)) & (b-1))
                              for i, b in enumerate(identity)]
        for places in combinations(range(2*m), m):
            for perm in permutations(t):
                a, b = iter(s), iter(perm)
                order = [next(a if j in places else b) for j in range(2*m)]
                predicted = {min(i, i+m, key=order.index) for i in s}
                assert predicted == greedy(columns, (), order)
                for i, x in enumerate(t):
                    prefix = order[:order.index(x)]
                    sample = [z for z in prefix if z < m]
                    forced = x in greedy(columns, set(t)-{x}, sample+[x])
                    possible = x in greedy(columns, (), sample+[x])
                    assert forced == possible == (x in predicted)
                count += 1
    return count


if __name__ == '__main__':
    print(check(4), 'triangular matrix/order combinations passed')
