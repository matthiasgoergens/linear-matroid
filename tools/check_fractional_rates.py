"""Exact check for notes/sampling/FRACTIONAL_POOLS.md."""
from fractions import Fraction as Q
import check_union_rates as grid

t,b,c,e,C,E,g,w,s = map(Q, "1.0391041 2.0080043 2.0971192 1.1006048 2.1196365 1.3826693 .3678038 .7113684 .9051468".split())
d = Q(".2915")
slopes = [s, Q("1.07"), Q("1.12"), Q("1.17"), t, Q("1.2760922")]


def credit(a, f, coverage):
    tau = (a-f)/b
    assert 0 < tau < Q(".5")
    step = tau/128
    assert coverage < 1 - (1-step+step**2/2)**128
    h = b*d*coverage
    assert Q(".41") < (f+h)/(a+f) < Q(".45")
    return h


if __name__ == "__main__":
    h = credit(c,e,Q(".3912"))
    H = credit(C,E,Q(".3072"))
    assert max(slopes)*(b+max(c,C)+2*w*g) < 7
    worst, margin = grid.grid_bound(150,t,c,e,C,E,g,w,slopes,h,H,b,d)
    print("Grid minimum:", worst, "continuous lower bound:", margin, float(margin))
    assert margin > Q(".00012")
