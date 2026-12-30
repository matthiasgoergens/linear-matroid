"""Check the delayed-winner family. Parallel backup copies collapse
to one representative under the event that each type is sampled."""
from check_batch_compression import greedy, insert
from check_release_screen import subsets


def check(k, n):
    # rows t (trigger coordinates), e, z (target coordinates)
    rows = list(range(k+1+n))
    t, e, z = rows[:k], k, rows[k+1:]
    cols = [1 << j for j in rows]
    u = (1 << (k+1))-1

    def add(values):
        start = len(cols)
        cols.extend(values)
        return list(range(start, len(cols)))

    triggers = add(cols[j] for j in t)
    targets = add(cols[j] for j in z)
    backups = add([u]+[u ^ cols[j] for j in z])
    order = triggers + targets + [e] + backups + t + z
    v = set(order)-set(rows)
    cases = 0
    for d in subsets(triggers):
        active = v-d
        assert greedy(cols, order, d, active | set(rows)) & active == set(triggers+targets)-d
        for s in subsets(active-set(backups)):
            h = greedy(cols, order, d, s | set(backups+rows)) & active
            hits = set()
            for y in active:
                basis = {}
                for x in d | h | set(rows).intersection(order[:order.index(y)]):
                    insert(basis, cols[x])
                if insert(basis, cols[y]):
                    hits.add(y)
            expected = set(triggers)-d-s
            if not expected:
                expected = set(targets)-s
            assert hits == expected, (d, s, h, expected, hits)
            cases += 1
    return cases


if __name__ == '__main__':
    print(sum(check(k, n) for k in range(1, 6) for n in range(1, 5)),
          'contracted sets and sample patterns passed')
