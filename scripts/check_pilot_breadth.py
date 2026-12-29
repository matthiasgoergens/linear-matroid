"""Enumerate contractions, closure traces and all pilot samples on small inputs."""
from collections import Counter
from random import Random
from check_layer_demand import bits, subs

rng = Random(6302)
stats = Counter()


def check(n):
    e = (1 << n)-1
    resources = rng.randrange(1, 2*n+1)
    rows = [rng.randrange(1 << resources) for _ in range(n)]
    covered = [0]
    for row in rows:
        covered += [s | row for s in covered]
    cap = rng.randrange(1, resources+1)
    f = [min(cap, s.bit_count()) for s in covered]
    width = [0]
    for a in range(1, e+1):
        width.append(max(width[a ^ x] + (f[a] > f[a ^ x]) for x in bits(a)))
    for c in subs(rng.randrange(e+1)):
        if any(f[a] < a.bit_count() for a in subs(c)):
            continue
        live = e ^ c
        g = {a: min(f[a | b]-b.bit_count() for b in subs(c)) for a in subs(live)}
        stats['minors'] += 1

        def rank(a, q):
            return min(g[b]+q*(a ^ b).bit_count() for b in subs(a))

        prev = winners = p = 0
        layers = []
        for x in bits(live):
            p |= x
            r = rank(p, 1)
            if r > winners.bit_count():
                winners |= x
            t = 0
            for a in subs(p):
                if g[a]+(p ^ a).bit_count() == r:
                    t |= a
            if t != prev:
                layers.append((prev, (t ^ prev) & winners))
                prev = t
        layers.append((prev, live ^ prev))
        family = {0}
        for t, w in layers:
            local = set()
            for a in subs(w):
                k = sum(x for x in bits(w) if g[t | a | x] == g[t | a])
                assert k.bit_count() <= g[t | a]-g[t]
                local.add(k)
            family = {a | b for a in family for b in local}
        for d in subs(winners):
            codes = set()
            for trace in {d & a for a in family}:
                code = 0
                for t, w in layers:
                    before = code
                    for x in bits(w & trace):
                        if g[t | code | x] > g[t | code]:
                            assert f[code | x] > f[code]
                            code |= x
                    assert sum(x for x in bits(w & d)
                               if g[t | code | x] == g[t | code]) == w & trace
                    assert before & t == before
                assert code.bit_count() <= width[e] and code not in codes
                codes.add(code)
                stats['traces'] += 1
        for q in (2, 3, 5):
            ranks = {a: rank(a, q) for a in subs(live)}
            for a in subs(live):
                excess = max(q*(k & a).bit_count()-k.bit_count() for k in family)
                accepted = sum(ranks[a & (2*x-1)]-ranks[a & (x-1)]
                               for x in bits(a & winners))
                assert q*(a & winners).bit_count()-accepted <= excess
                assert ranks[a]-accepted <= winners.bit_count()-q*(a & winners).bit_count()+excess
                stats['samples'] += 1


if __name__ == '__main__':
    for _ in range(180):
        check(rng.randrange(3, 9))
    print(stats)
