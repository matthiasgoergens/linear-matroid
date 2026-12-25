"""Check finite neighbourhood inequalities from CHANNEL_SPLIT.md."""
from math import ceil, log
from random import Random


def metric(samples):
    cols = list(zip(*samples))
    return [[sum(x != y for x, y in zip(u, v)) / len(u)
             for v in cols] for u in cols]


def kernel(row, cap, k, r):
    z = [max(0., 1-x/r) for x in row]
    top = sorted(range(len(z)), key=z.__getitem__, reverse=True)[:cap]
    norm = sum(z[i]**k for i in top)**(1/k)
    weights = [(x/norm)**k if i in top else 0. for i, x in enumerate(z)]
    return norm, weights


def tv(a,b):
    return sum(abs(x-y) for x,y in zip(a,b))/2


def check(seed=294):
    rng = Random(seed)
    moves = capped = regular_moves = 0
    for _ in range(200):
        cap = rng.randrange(2,15)
        k = max(2, ceil(log(2*cap)))
        r = rng.choice((.06,.12,.24,.4))
        rows = []
        for j in range(100):
            centres = [rng.randrange(2) for _ in range(4)]
            rows.append([centres[i%4] ^ (rng.random() < (.01 if j<50 else .14))
                         for i in range(20)])
        now = metric(rows)
        later = [metric(rows[:50]), metric(rows[50:])]
        for i, row in enumerate(now):
            f, w = kernel(row,cap,k,r)
            reg = sum(d<r for d in row)<=cap
            capped += int(not reg)
            avg = 0.
            for new in later:
                f1, w1 = kernel(new[i],cap,k,r)
                plane = sum(v**(1-1/k)*(1-d/r) for v,d in zip(w,new[i]))
                remainder = f1-plane
                assert remainder >= -1e-10
                avg += plane/2
                if not reg or sum(d<r for d in new[i])>cap:
                    continue
                diff = tv(w,w1)
                assert remainder + 1e-10 >= f1*diff**2/k
                regular_moves += int(diff>1e-6)
            assert abs(avg-f)<1e-10
            for j,d in enumerate(row):
                if reg and sum(x<r for x in now[j])<=cap:
                    _, other = kernel(now[j],cap,k,r)
                    assert tv(w,other) <= 6*k*d/r+1e-10
            moves += 1
    assert capped and regular_moves
    print(moves, 'rows,', capped, 'truncated,', regular_moves,
          'nontrivial regular changes')


if __name__ == '__main__':
    check()
