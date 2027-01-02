"""Rational interval certificate for the two-point obstruction in TRIM_REPLAY.md."""
from fractions import Fraction as F
from math import comb


class Poly:
    """Power coefficients in increasing order."""
    def __init__(self, *cs):
        self.cs = cs

    def __add__(self, other):
        rhs = other if isinstance(other, Poly) else Poly(other)
        n = max(len(self.cs), len(rhs.cs))
        return Poly(*(sum(p.cs[i] for p in (self, rhs) if i < len(p.cs)) for i in range(n)))

    __radd__ = __add__

    def __neg__(self):
        return Poly(*(-x for x in self.cs))

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if not isinstance(other, Poly):
            return Poly(*(other*x for x in self.cs))
        terms = [F(0)] * (len(self.cs)+len(other.cs)-1)
        for i, a in enumerate(self.cs):
            for j, b in enumerate(other.cs):
                terms[i+j] += a*b
        return Poly(*terms)

    __rmul__ = __mul__

    def positive(self, a, b, depth=16):
        # Coefficients of (1+x)^n P((a+bx)/(1+x)), x >= 0.
        n = len(self.cs)-1
        terms = [F(0)] * (n+1)
        for i, v in enumerate(self.cs):
            for j in range(i+1):
                for k in range(n-i+1):
                    terms[j+k] += v*comb(i,j)*a**(i-j)*b**j*comb(n-i,k)
        if min(terms) > 0:
            return 1
        if not depth:
            raise AssertionError((a,b,self.cs,terms))
        m = (a+b)/2
        return self.positive(a,m,depth-1) + self.positive(m,b,depth-1)


if __name__ == '__main__':
    h, d = F('.82'), F('.2906')
    start, end = F('.412'), F('2.5')
    t = Poly(0, 1)
    low = F('.48')-F('.102')*t
    p = t*low
    deficit = 1-low-p
    assert start*(F('.48')-F('.102')*start) > 1-h
    count = 0
    for a,b,r in [(start,1/h,t*h), (1/h,end,Poly(1))]:
        excess = h+r-1
        for test in (deficit, h-p, excess,
                     excess*(d-p*low)+deficit*(d-r*h),
                     excess*p*(d-low)+deficit*r*(d-(1-h))):
            count += test.positive(a,b)
    print(f'10 strict inequalities verified on {count} rational subintervals')
