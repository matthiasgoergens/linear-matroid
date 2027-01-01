"""Direct finite-field greedy versus hidden digit ranks and comparison decoder."""
from itertools import product
from random import Random


def test(q, modulus, trials):
    m = 3
    d = (m*(q-1)-1)//2
    rng = Random(q)
    F = list(range(q))
    V = list(product(F, repeat=m))
    zero = V[0]
    axes = [tuple(int(i == j) for i in range(m)) for j in range(m)]

    def mul(a, b):
        x = 0
        while b:
            if b & 1:
                x ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= modulus
        return x

    times = [[mul(a,b) for b in F] for a in F]
    inv = [0]+[times[a].index(1) for a in F[1:]]
    def add(x, y):
        return tuple(a ^ b for a,b in zip(x,y))

    def scale(t,x):
        return tuple(times[t][b] for b in x)

    def dot(x,y):
        a,b,c = [times[u][v] for u,v in zip(x,y)]
        return a ^ b ^ c

    def power(a,k):
        r = 1
        for _ in range(k):
            r = times[r][a]
        return r

    mon = [x for x in V if sum(x) <= d]
    assert len(mon)*2 == len(V)
    def eval_at(x, e):
        a,b,c = [power(u,t) for u,t in zip(x,e)]
        return times[times[a][b]][c]

    cols = {x:bytes(eval_at(x,e) for e in mon) for x in V}
    tables = [bytes(t+[0]*(256-q)) for t in times]

    def greedy(order):
        piv = {}
        G = set()
        for x in order:
            z = cols[x]
            for i in range(len(z)):
                if not z[i]:
                    continue
                if i not in piv:
                    piv[i] = int.from_bytes(z.translate(tables[inv[z[i]]]),'big')
                    G.add(x)
                    break
                r = int.from_bytes(z,'big') ^ int.from_bytes(
                    piv[i].to_bytes(len(z),'big').translate(tables[z[i]]),'big')
                z = r.to_bytes(len(z),'big')
        return G

    def decode(sort):
        forms = []
        digit = []
        for _ in range(m):
            v = next(z for z in V[1:] if not any(dot(f,z) for f in forms))
            def first(a):
                return sort(F, key=lambda t: add(a,scale(t,v)))
            seq = first(zero)
            f = tuple(first(e)[0] ^ seq[0] for e in axes)
            assert dot(f,v) == 1
            forms.append(f)
            digit.append({t:i for i,t in enumerate(seq)})
        return {x for x in V if sum(r[dot(f,x)] for f,r in zip(forms,digit)) <= d}

    for _ in range(trials):
        while True:
            U = rng.sample(V[1:],m)
            if not any(not any(dot(f,z) for f in U) for z in V[1:]):
                break
        perm = [rng.sample(F,q) for _ in range(m)]
        key = {x:tuple(r[dot(f,x)] for f,r in zip(U,perm)) for x in V}
        gold = greedy(sorted(V,key=key.get))
        assert gold == {x for x in V if sum(key[x]) <= d}
        def oracle(items, *, key, order=key):
            return sorted(items, key=lambda t: order[key(t)])
        assert gold == decode(oracle)
    tails = [sum(1 for x in mon if x[0] == i) for i in F]
    assert min(tails)*8 == q*(q+2)
    print(q, trials, 'orders, section sizes', tails)


if __name__ == '__main__':
    test(2, 3, 50)
    test(4, 7, 50)
    test(8, 11, 5)
