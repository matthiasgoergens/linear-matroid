"""Check the deterministic vote margin for every release, in both directions."""
from collections import Counter
from math import comb
from check_reservation_paths import families


def check():
    stats = Counter()
    for bases in families():
        if not any(63 ^ b in bases for b in bases):
            continue
        stats['matroids'] += 1
        counts = {tuple(((a >> i) & 1) + ((b >> i) & 1) for i in range(6))
                  for a in bases for b in bases}
        full = max(counts)
        sets = [set(i for i in range(6) if s >> i & 1) for s in range(64)]
        opt = [max(c for c in counts if all(c[i] == 1 for i in sets[63 ^ s]))
               for s in range(64)]
        # Nonuniform probabilities 1/3, 2/3 and 1, weights scaled by 2.
        rates = [1, 2, 3, 2, 1, 3]
        layer = Counter()
        sample_total = all_total = 0
        for s, sample in enumerate(sets):
            stats['masks'] += 1
            c = opt[s]
            held = sets[63 ^ s]
            votes = [opt[s | (1 << i)][i] - 1 for i in range(6)]
            a = sum(votes[i]*(full[i]-1) for i in sample)
            layer[len(sample)] += a
            mass = 1
            for i, z in enumerate(rates):
                mass *= z if i in sample else 3-z
            total = sum(votes[i]*(full[i]-1) for i in range(6))
            assert total >= len(sample)
            all_total += mass * 2 * total
            sample_total += mass * sum((6//rates[i])*votes[i]*(full[i]-1) for i in sample)
            for i in held:
                later = opt[s | (1 << i)]
                assert sum(abs(x-y) for x, y in zip(later, c)) <= 2
                score = sum((x-1)*(f-1) for x, f in zip(later, full))
                assert score <= a + votes[i]*(full[i]-1) + 1
            def arc(i, j):
                d = list(c)
                d[i] -= 1
                d[j] += 1
                return i > j and tuple(d) in counts
            for i in held:
                up = any(arc(j, i) for j in sample)
                down = any(arc(i, j) for j in sample)
                assert not (up and down)
                assert votes[i] == int(up) - int(down)
            for sign in [1, -1]:
                vote = [v or (sign if i in held else 0) for i, v in enumerate(votes)]
                margin = sum(v * (f-1) for v, f in zip(vote, full))
                assert margin >= len(sample)
                stats['tight nontrivial'] += margin == len(sample) and 0 < s < 63
                stats['tests'] += 1
        assert sample_total == all_total >= 2*sum(rates)*3**5
        for j in range(7):
            assert 6*layer[j] >= (j*j-6+j)*comb(6,j)
            stats['layers'] += 1
    print(stats)


if __name__ == '__main__':
    check()
