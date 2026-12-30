"""Exhaust the conditional matching bound, including the adaptive scan."""
from itertools import permutations
from random import Random
from check_rank_list import bits, small_matroids, subsets


def check(rank, basis, order):
    position = {x: i for i, x in enumerate(order)}
    answer = {}
    for s in subsets(basis):
        c = basis ^ s
        got = 0
        for x in order:
            if rank[c | x] > rank[c]:
                got |= x
            c |= x
        assert got.bit_count() == s.bit_count()
        answer[s] = got

    def vote(s, i):
        x = answer[s | i] ^ answer[s]
        assert x in position and not answer[s] & x
        return position[x]

    count = 0
    for s in subsets(basis):
        old = {i: vote(s, i) for i in bits(basis ^ s)}
        starts = set(old.values())
        cost = 0
        for extra in subsets(basis ^ s):
            count += 1
            live = set(old)
            current = s
            tokens = []
            used = set()
            matched = {}
            for start in sorted(starts):
                group = {i for i in live if old[i] == start}
                tokens.clear()
                previous = -1
                before = answer[current]
                while group:
                    now, i = min((vote(current, i), i) for i in group)
                    assert start <= now and previous <= now
                    previous = now
                    group.remove(i)
                    live.remove(i)
                    if i & extra:
                        current |= i
                        if now not in starts:
                            tokens.append(now)
                        assert all(vote(current, j) > now for j in group)
                    elif tokens:
                        z = tokens.pop()
                        assert z not in used
                        assert (answer[current] ^ before) & order[z]
                        used.add(z)
                        matched[i] = z
            assert current == s | extra
            for i, z in matched.items():
                assert old[i] < z < vote(current, i)
                assert (answer[current] ^ answer[s]) & order[z]
                assert z not in starts
            cost += (len(old) - extra.bit_count() - len(used)) * 2**extra.bit_count()
        assert cost <= 2 * len(starts) * 3**len(old)
    return count


def binary(rng, r):
    vec = [1 << i for i in range(r)] + [rng.randrange(1, 1 << r) for _ in range(r)]
    rank = []
    for s in range(1 << len(vec)):
        span = {0}
        for i, v in enumerate(vec):
            if s >> i & 1:
                span |= {x ^ v for x in span}
        rank.append(len(span).bit_length() - 1)
    order = list(bits((1 << len(vec)) - 1))
    rng.shuffle(order)
    return check(rank, (1 << r) - 1, order)


if __name__ == '__main__':
    count = 0
    for n in range(5):
        for rank in small_matroids(n):
            for basis in subsets((1 << n) - 1):
                if basis.bit_count() == rank[basis] == rank[-1]:
                    for order in permutations(bits((1 << n) - 1)):
                        count += check(rank, basis, order)
    print(count, 'small draws')
    rng = Random(418)
    print(sum(binary(rng, 6) for _ in range(25)), 'binary draws')
