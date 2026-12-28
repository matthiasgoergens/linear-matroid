"""Check the deterministic vote margin for every release, in both directions."""
from collections import Counter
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
        for s, sample in enumerate(sets):
            stats['masks'] += 1
            c = opt[s]
            held = sets[63 ^ s]
            votes = [opt[s | (1 << i)][i] - 1 for i in range(6)]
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
    print(stats)


if __name__ == '__main__':
    check()
