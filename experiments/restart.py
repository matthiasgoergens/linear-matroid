"""Direct rank checks for the binary family in RESTART.md."""
from rank_split import rank


def check(m):
    assert m >= 2 and m % 2 == 0
    x = list(range(m + 1))
    y = list(range(m + 1, 2*m + 2))
    g, h = 2*m + 2, 2*m + 3
    v = {a: 1 << i for i, a in enumerate(y + [h])}
    v[x[0]] = v[h]
    v[g] = v[h] ^ v[y[0]]
    for i in range(1, m + 1):
        v[x[i]] = v[y[i]] ^ (0 if i % 2 else v[y[i-1]])
        v[g] ^= v[x[i]]

    def r(labels):
        return rank(v[i] for i in labels)

    def winners(seq, fixed=()):
        seen = list(fixed)
        out = set()
        for a in seq:
            if r(seen + [a]) > r(seen):
                out.add(a)
                seen.append(a)
        return out

    p = [x[0]]
    for i in range(m, 0, -2):
        p.extend([x[i], x[i-1], y[i], y[i-1]])
    p.append(y[0])
    q = [y[0]] + [a for pair in zip(y[1:], x[1:]) for a in pair] + [x[0]]
    assert winners([g]+p+[h]) == set(x+[g])
    assert winners([h]+q+[g]) == set(y+[h])
    assert winners(q, [g]) == set(y)
    assert winners(q)-set(y) == {x[0]}

    def dots(t):
        out = {}
        for a in x:
            s = [g] + t[:t.index(a)]
            if r(s+[a]) == r(s):
                continue
            for b in q:
                s.append(b)
                if r(s+[a]) == r(s):
                    out[a] = b
                    break
        return out

    before = dots(p)
    after = dots(p[1:]+[x[0]])
    assert before == dict(zip(x, [y[-1]]+y[:-1]))
    assert after == dict(zip(x[1:], y[1:]))
    for i, a in enumerate(x):
        assert r([g, y[0]]+[b for b in x if b != a]) == m+2
        support = {b for b in y if r([h, a]+[c for c in y if c != b]) == m+2}
        assert support == (set() if not i else {y[i]} if i % 2 else {y[i], y[i-1]})
    print(f'm={m}: {1+m//2} old dots cross columns, {len(after)} repaired-order dots verified')


if __name__ == '__main__':
    for m in (2, 4, 8, 16, 32, 64):
        check(m)
