"""Exact grid certificate for notes/sampling/UNION_RATES.md."""
from fractions import Fraction as Q
from math import isqrt

t,b,c,e,C,E,g,w,s = map(Q, "1.2323074 1.8543993 2.2896579 .9537562 2.5714021 1.0084774 .4948146 .8084217 .9219455".split())
d = Q(".299")
slopes = [s, Q("1.07"), Q("1.12"), Q("1.17"), t, Q("1.2567295")]


def lower(x, p, a, f, h=None, b=b, d=d):
    if h is None:
        h = (a-f)*d
    base = 1-x-p+b*(p*x-d)-p*a*d
    A, B = 1-x, p*(a-h)
    # Lower bound for inf_{0<=u<1} A*u/(1-u)-B*u
    loss = 0
    if B > A:
        product = A*B
        scale = 10**9
        root = Q(isqrt(product.numerator*scale**2//product.denominator), scale)
        loss = A+B-2*root
    return base + min(p*(f*(1-x)+h), p*a*x-loss)


def verify(n):
    for a,f in [(c,e),(C,E)]:
        assert 0 < a-f < Q(".85")*b
        assert (f+(a-f)*d)/(a+f) < Q(".42")
    assert max(slopes)*(b+max(c,C)+2*w*g) < 7
    worst, margin = grid_bound(n, t, c, e, C, E, g, w, slopes)
    print("Grid minimum:", worst, "continuous lower bound:", margin)
    if worst <= Q(1,5000) or margin <= Q(12,100000):
        raise ValueError("insufficient margin")


def grid_bound(n, t, c, e, C, E, g, w, slopes, h=None, H=None, b=b, d=d):
    grid = sorted({Q(i,n) for i in range(n+1)} | {1/m for m in slopes if m > 1})
    first = [(q, p, (1-w)*lower(q,p,c,e,h,b,d)) for q in grid for p in [min(t*q,1)]]
    choices = []
    for m in slopes:
        second = [(v, r, w*lower(v,r,C,E,H,b,d)) for v in grid for r in [min(m*v,1)]]
        values = [min(L+R+w*g*(p*q+r*v-2*max(p,r)*min(q,v))
                      for v,r,R in second) for q,p,L in first]
        choices.append([min(x,y) for x,y in zip(values,values[1:])])
    worst = min(map(max,zip(*choices)))
    return worst, worst-Q(7,4*n*n)


if __name__ == "__main__":
    verify(150)
