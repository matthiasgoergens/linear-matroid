"""Audit the binary refinement example by elimination in each interval."""


def pairs(n):
    result = []
    for i in range(n):
        e = v = 1 << i
        d = 1
        while d <= i:
            v ^= 1 << (i-d)
            d = 2*d+1
        result.append((e, v))
    return result


def greedy(columns, lo, hi):
    # Contract all earlier pairs by inserting their actual columns first.
    basis = {}

    def insert(v):
        while v:
            pivot = v.bit_length()-1
            if pivot not in basis:
                basis[pivot] = v
                return True
            v ^= basis[pivot]
        return False

    for pair in columns[:lo]:
        for v in pair:
            insert(v)
    assert len(basis) == lo
    chosen = 0
    for i in reversed(range(lo, hi)):
        for j, v in enumerate(columns[i]):
            if insert(v):
                chosen |= 1 << (2*i+j)
    assert len(basis) == hi
    return chosen


def audit(n):
    columns = pairs(n)
    opt = {}
    for lo in range(n):
        for hi in range(lo+1, n+1):
            h = (hi-lo)//2
            expected = ((1 << (2*h))-1) << (2*(hi-h))
            if (hi-lo) % 2:
                # The middle winner alternates between e and v.
                expected |= 1 << (2*(lo+h) + h % 2)
            answer = greedy(columns, lo, hi)
            assert answer == expected, (lo, hi, answer, expected)
            opt[lo, hi] = answer
    cuts = 0
    for (lo, hi), before in opt.items():
        for mid in range(lo+1, hi):
            after = opt[lo, mid] | opt[mid, hi]
            assert (before ^ after).bit_count() == 2*min(mid-lo, hi-mid), (lo, mid, hi)
            cuts += 1
    print(f"{n} pairs, {len(opt)} intervals and {cuts} cuts passed.")


def scan(cols, order, lo, hi):
    basis = {}

    def add(x):
        v = cols[x]
        while v:
            i = v.bit_length()-1
            if i not in basis:
                basis[i] = v
                return True
            v ^= basis[i]
        return False

    for x in range(lo):
        add(x)
    return {x for x in order if lo <= x < hi and add(x)}


def glue(rng, order, lo, hi, cols, expected):
    if hi == lo+1:
        cols[lo] = rng.randrange(2) << lo
        winners = {lo} if cols[lo] else set()
    else:
        mid = rng.randrange(lo+1, hi)
        left = glue(rng, order, lo, mid, cols, expected)
        right = glue(rng, order, mid, hi, cols, expected)
        # Fresh directions for right nonwinners, each assigned just once.
        winners = left | right
        free = []
        for x in order:
            if mid <= x < hi and x not in right:
                free.append(x)
            if x in left and free and rng.randrange(2):
                y = free.pop(rng.randrange(len(free)))
                cols[y] ^= cols[x]
                winners.remove(x)
                winners.add(y)
    expected[lo, hi] = winners
    return winners


def check_glue():
    from random import Random
    rng = Random(3901)
    count = 0
    for _ in range(1000):
        n = rng.randrange(2, 48)
        order = list(range(n))
        rng.shuffle(order)
        cols, expected = {}, {}
        glue(rng, order, 0, n, cols, expected)
        for (lo, hi), winners in expected.items():
            assert scan(cols, order, lo, hi) == winners
            count += 1
    print(f"Binary gluing passed on {count} tree nodes.")


def extremal():
    for depth in range(1, 10):
        n = 1 << depth
        cols = [v for pair in pairs(n//2) for v in pair]
        order = list(reversed(range(n)))
        prev = scan(cols, order, 0, n)
        changes = 0
        for j in range(1, depth+1):
            size = n >> j
            ans = set().union(*(scan(cols, order, i, i+size)
                                for i in range(0, n, size)))
            changes += len(prev ^ ans)
            prev = ans
        assert changes == n*(depth+1)//2
    print("Sharp balanced bound attained at depths 1 through 9.")


if __name__ == '__main__':
    audit(96)
    check_glue()
    extremal()
