"""Enumerate all pin sets and all prefixes on small binary two-base inputs."""
from itertools import product
from check_core_thinning import ranks


def check(rank):
    n = len(rank).bit_length() - 1
    labels = range(1 << n)
    size = int.bit_count
    # rho = 1/2 and tilt = 1/8. Scale the objective by eight.
    slack = [8*rank[a]-4*size(a) for a in labels]
    cost = [slack[a]+size(a) for a in labels]
    decode = []
    for pins in labels:
        supersets = [a for a in labels if pins & a == pins]
        best = min(cost[a] for a in supersets)
        a = (1 << n)-1
        for b in supersets:
            if cost[b] == best:
                a &= b
        assert cost[a] == best
        decode.append(a)
    for prefix in labels:
        choices = [decode[d] for d in labels if d & prefix == d]
        for a in choices:
            assert a & decode[prefix] == a
            assert size(a & ~prefix) <= slack[prefix]
            assert slack[a] <= slack[prefix]+size(prefix & ~a)
        # Two independent pin sets. Nullity of the omitted part in the
        # reversed dual restriction equals the rank lost on deleting it.
        for a,b in product(choices,repeat=2):
            left = prefix & (a | b)
            assert 4*size(prefix ^ left) <= (
                8*(rank[prefix]-rank[left])+slack[a]+slack[b])


if __name__ == "__main__":
    count = 0
    for basis in product(range(1,8),repeat=3):
        rank = ranks((1,2,4)+basis)
        if rank[56] == 3:
            check(rank)
            count += 1
    assert count == 168
    print(count, "binary two-base presentations, all prefixes and pin pairs")
