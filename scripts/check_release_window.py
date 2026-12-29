"""Exhaust all sampled row subsets and second-pass seeds on small blocks."""
from itertools import product
from check_release_screen import subsets


def extend(span, x):
    return span | {a ^ x for a in span}


def scan(schedule, seed):
    h = list(seed)
    span = {0}
    for x in seed:
        span = extend(span, x)
    for i, x in schedule:
        if x >> i not in {z >> i for z in span}:
            h.append(x)
            span = extend(span, x)
    return h


def test(colors, d):
    n = len(colors)
    a = [(i, (1 << n) - (1 << i)) for i in reversed(range(n))]
    b = [(i, sum(1 << j for j in range(i, n) if colors[j] == c))
         for i in reversed(range(n)) for c in range(d)]
    schedule = a + b
    # Cost order inserts all types of stage i before row i.
    paid, span = 0, {0}
    for i in range(n):
        for j, x in schedule:
            if i == j and x not in span:
                span = extend(span, x)
                paid += 1
        span = extend(span, 1 << i)
    assert paid == len(set(colors))
    count = 0
    for t in subsets(range(n)):
        mask = sum(1 << i for i in t)
        seq = [(i, x & mask) for i, x in schedule]
        first = scan(seq, [])
        assert len(first) == len(t) and first == scan(seq[:n], [])
        for seed in subsets(first):
            second = scan(seq, seed)
            for width in range(2, n+1):
                rows = sorted(t)
                for start in range(0, len(rows), width):
                    window = rows[start:start+width]
                    dirs = len({colors[j] for j in window})
                    # All nonzero charges start on an actual retained
                    # coordinate at or after their nominal stage.
                    local = sum(window[0] <= (x & -x).bit_length()-1 <= window[-1]
                                for x in second)
                    assert dirs <= 1 + local
            count += 1
    return count


if __name__ == '__main__':
    cases = sum(test(colors, d) for d, n in [(2, 5), (3, 4)]
                for colors in product(range(d), repeat=n))
    print(cases, 'colouring, projection and seed combinations passed')
