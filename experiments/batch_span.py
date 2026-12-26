"""Check BATCH_SPAN.md by direct matching, scans and all restart subsets."""
from itertools import groupby
from random import Random
from interval_factor import indices, inverse
from rank_split import rank


def check(a, b, aux, p, q, rng):
    # Y is the identity. R stacks the auxiliary coordinates below A.
    n = len(a)
    X, Y = range(n), range(n, 2*n)
    P, Q = map(lambda l: {x:i for i,x in enumerate(l)}, (p,q))
    inv = inverse(a)
    assert all(P[x] < P[n+j] for j in X for x in indices(inv[j]))
    assert all(Q[n+j] < Q[x] for x in X for j in indices(a[x] | b[x]))

    def components(edges):
        c = list(range(2*n))
        for x,y in edges:
            i,j = c[x],c[y]
            c = [j if z == i else z for z in c]
        return c

    row = components((x,n+j) for j in X for x in indices(inv[j]) if Q[n+j] < Q[x])
    col = components((x,n+j) for x in X for j in indices(b[x]) if P[x] < P[n+j])
    mate = {}
    def augment(x, seen):
        for y in Y:
            if y in seen or P[x] > P[y] or Q[x] < Q[y]:
                continue
            if row[x] != row[y] or col[x] != col[y]:
                continue
            seen.add(y)
            if y not in mate or augment(mate[y], seen):
                mate[y] = x
                return True
        return False
    loss = n - sum(augment(x, set()) for x in X)
    runs = [list(g) for is_y,g in groupby(q, key=lambda i: i in Y) if is_y]
    marks, heights, h = [], {}, 0
    for x in q:
        if x in Y:
            h += 1
        else:
            if rank([aux[i] for i in marks+[x]]) > len(marks):
                marks.append(x)
                heights[x] = h
            h -= 1

    def bill(t):
        T = {x:i for i,x in enumerate(t)}
        cols, missed = [], 0
        for x in t:
            v = a[x] if x in X else 1 << (x-n)
            if rank(cols+[v]) > len(cols):
                cols.append(v)
                missed += x in Y
        total = missed
        for run in runs:
            past = [aux[x] for x in X if Q[x] < Q[run[0]]]
            exposed = [aux[x] for x in X if T[x] < max(T[y] for y in run)]
            total += min(len(run), 4*(rank(past+exposed)-rank(past)))
        assert loss <= total
        return total

    costs = []
    for mask in range(1 << len(marks)):
        reset = {marks[i] for i in indices(mask)}
        t, block, j, cost = [], [], 0, 0
        for i,x in enumerate(q):
            if x in Y and (not i or q[i-1] in X):
                j += 1
            if x in reset:
                cost += heights[x]
                t.extend(sorted(block, key=P.get))
                t.append(x)
                block, j = [], 0
            else:
                block.append(x)
                if x in heights:
                    cost += 4*j
        t.extend(sorted(block, key=P.get))
        assert bill(t) <= cost
        costs.append(cost)
    # A general common extension, with a random positive combination of positions.
    w = rng.random()
    bill(sorted(p, key=lambda x: w*P[x]+(1-w)*Q[x]))
    return loss, costs[0], costs[-1], min(costs)


def trial(rng):
    n, k = rng.randint(3,11), rng.randint(1,3)
    a = [1<<i for i in range(n)]
    for _ in range(rng.randrange(3*n)):
        i,j = rng.sample(range(n),2)
        a[i] ^= a[j]
    aux = [rng.randrange(1<<k) for _ in a]
    shift = [1 << rng.randrange(n) for _ in range(k)]
    b = a.copy()
    for i in range(n):
        for j in indices(aux[i]):
            b[i] ^= shift[j]

    def extension(deps):
        seq = []
        while len(seq) < 2*n:
            seq.append(rng.choice([x for x in range(2*n) if x not in seq
                                   and deps.get(x, set()).issubset(seq)]))
        return seq
    p = extension({n+i:set(indices(v)) for i,v in enumerate(inverse(a))})
    q = extension({i:{n+j for j in indices(a[i]|b[i])} for i in range(n)})
    return check(a,b,aux,p,q,rng)


if __name__ == '__main__':
    rng = Random(1297)
    trials = [trial(rng) for _ in range(1500)]
    print('1500 trials, positive loss:', sum(t[0]>0 for t in trials))
    for m in (8,16,32):
        n = 2*m+1
        a = [1<<i for i in range(n)]
        b = [0]+a[1:-1]+[0]
        aux = [1]+[0]*(n-2)+[2]
        p = list(range(2*n))
        q = list(range(n,n+m))+list(range(m))+[v for i in range(m,n) for v in (n+i,i)]
        result = check(a,b,aux,p,q,rng)
        assert result == (2,4*(m+3),m+1,5)
        print(m, 'loss, pay all, restart all, mixed:', result)
