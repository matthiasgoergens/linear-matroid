"""Compare unordered batch insertion with every prefix of a greedy scan."""
from functools import lru_cache
from itertools import combinations, permutations, product
from random import Random

from check_batch_repair import scan, vamos
from check_boundary import greedy
from circuit_birth import INITIAL, births, insert, prepare


def check(rank, seq, C):
    U = set(seq)-C
    u_order = [x for x in seq if x in U]
    B = scan(rank, set(), u_order)
    expected = {}
    prefix = set()
    for pivot in [INITIAL] + u_order:
        if pivot is not INITIAL:
            prefix.add(pivot)
        base = rank(prefix)
        circuits = set()
        for k in range(1, len(C)+1):
            for subset in combinations(C, k):
                d = frozenset(subset)
                if rank(prefix | d) < base+k and not any(e < d for e in circuits):
                    circuits.add(d)
                    expected.setdefault(d, pivot)
        # Rank drops seen by every restriction of the incoming batch.
        if pivot is not INITIAL:
            for k in range(len(C)+1):
                for subset in combinations(C, k):
                    a = set(subset)
                    dropped = pivot in B and rank(a | prefix) == rank(a | (prefix-{pivot}))
                    assert dropped == any(e <= a and p == pivot for e, p in expected.items())

    def greatest(batch):
        return [max(s, key=seq.index) for s in batch]

    def before(x, y):
        assert x in B and y in B and x != y
        return seq.index(x) < seq.index(y)

    actual = births(rank, U, C, B, greatest, before)
    assert actual == expected, (seq, C, expected, actual)
    assert births(rank, U, C, B, greatest) == expected
    result = insert(rank, U, C, B, greatest)
    assert result == scan(rank, set(), seq)
    query = prepare(rank, U, C, B, greatest)
    assert query(C) == result
    for states in product(range(3), repeat=len(C)):
        keep = {x for x, v in zip(C, states) if v == 1}
        contract = {x for x, v in zip(C, states) if v == 2}
        assert query(keep, contract) == scan(rank, contract,
            [x for x in seq if x in U or x in keep])
    return len(actual), 3**len(C)


def binary(columns):
    @lru_cache(None)
    def cached(a):
        return len(greedy(columns, (), a))
    return lambda a: cached(frozenset(a))


def main():
    rng = Random(7191)
    total = count = queries = 0
    for cols in product(range(4), repeat=4):
        rank = binary(cols)
        for mask in range(16):
            amount, tests = check(rank, list(range(4)), {x for x in range(4) if mask >> x & 1})
            total += amount
            queries += tests
            count += 1
    for seq in permutations(range(5)):
        amount, tests = check(binary([1, 2, 4, 3, 7]), seq, {2, 3, 4})
        total += amount
        queries += tests
        count += 1
    for i in range(1000):
        n = 8 if i % 3 == 0 else rng.randrange(1, 13)
        seq = rng.sample(range(n), n)
        C = set(rng.sample(range(n), rng.randrange(min(7, n)+1)))
        if i % 3 == 0:
            rank = vamos
        elif i % 3 == 1:
            r = rng.randrange(n+1)
            rank = lambda a: min(r, len(a))
        else:
            width = rng.randrange(1, n+1)
            rank = binary([rng.getrandbits(width) for _ in seq])
        amount, tests = check(rank, seq, C)
        total += amount
        queries += tests
        count += 1
    print(count, 'batch insertions checked,', total, 'circuit births,', queries, 'minor answers')


if __name__ == '__main__':
    main()
