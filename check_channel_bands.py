"""Finite posterior mixtures for the adaptive minority-weighted kernel."""
from math import ceil, e, log
from random import Random
from check_channel_split import metric, kernel, tv


def state(rows):
    return [sum(col)/len(rows) for col in zip(*rows)], metric(rows)


def check():
    rng = Random(359)
    moves = capped = crosses = 0
    for _ in range(200):
        cap = rng.randint(2,12)
        k = max(2, ceil(log(2*cap)))
        lam = rng.choice((.1,.15,.2))
        rows = []
        for i in range(160):
            centres = [rng.random() < p for p in (.03,.25,.5,.8)]
            rows.append([centres[j%4] ^ (rng.random()<(.005 if i<80 else .04))
                         for j in range(24)])
        now, d = state(rows)
        future = [state(rows[:80]), state(rows[80:])]
        for i,p in enumerate(now):
            q = min(p,1-p)
            if q == 0:
                continue
            f, w = kernel(d[i],cap,k,lam*q)
            y = [v**(1-1/k) for v in w]
            assert sum(y) <= e+1e-10
            capped += int(sum(x<lam*q for x in d[i])>cap)
            avg = 0.
            for ps, ds in future:
                tangent = ps[i] if p <= .5 else 1-ps[i]
                q1 = min(ps[i],1-ps[i])
                crosses += int(q1 < tangent)
                plane = (sum(y)-e)*tangent-sum(v*x/lam for v,x in zip(y,ds[i]))
                avg += plane/2
                if q1 == 0:
                    assert plane <= 1e-10
                    continue
                f1, w1 = kernel(ds[i],cap,k,lam*q1)
                gap = (f1-e)*q1-plane
                assert gap >= -1e-10
                if sum(x<lam*q1 for x in ds[i]) <= cap:
                    assert gap+1e-10 >= q1*f1*tv(w,w1)**2/k
                    moves += int(tv(w,w1)>.25)
            assert abs(avg-q*(f-e)) < 1e-10
    assert moves and capped and crosses
    print(moves, 'large changes,', capped, 'capped rows,', crosses, 'minority switches')


if __name__ == '__main__':
    check()
