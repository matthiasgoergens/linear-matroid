"""Check automatic thresholds and every small deletion and independent contraction."""
from random import Random

from check_double_sample import E, KEYS, binary, greedy


def light_by_threshold(u, s):
    basis = greedy(u, s)
    out = basis
    for x in KEYS:
        if x & s:
            continue
        if (basis | x) in u:
            out |= x
        else:
            support = [y for y in KEYS if y & basis and ((basis ^ y) | x) in u]
            if support and x < max(support):
                out |= x
    return out


def check(r):
    u = {0}
    total = rescued = 0
    for k in range(1, 4):
        u = {a | b for a in u for b in r}
        bases = [greedy(u, s) for s in range(E+1)]
        for s in range(E+1):
            keep = light_by_threshold(u, s)
            assert keep == sum(x for x in KEYS if x & bases[s | x])
            for c in r:
                for d in range(E+1):
                    if d & c or d.bit_count() >= k:
                        continue
                    full = greedy(r, E & ~(d | c), c)
                    thin = greedy(r, keep & ~(d | c), c)
                    assert full == thin
                    total += 1
                    rescued += bool(full & ~greedy(r, E))
    return total, rescued


if __name__ == "__main__":
    rng = Random(171695)
    results = [check(binary(rng)) for _ in range(100)]
    print(sum(a for a, _ in results), "checks passed;",
          sum(b for _, b in results), "with a new winner")
