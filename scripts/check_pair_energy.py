"""Check two additional releases and biased derivative moments by enumeration."""
from fractions import Fraction
from random import Random

from check_boundary import greedy
from table_route import projected_union


def moments(q, answers, hits, denominator):
    """Use integer masses for the cube and scale back only after summing."""
    b = denominator
    p = Fraction(1, b)
    masks = range(1 << q)
    bits = [1 << i for i in range(q)]
    mass = [(b-1)**(q-s.bit_count()) for s in masks]
    total = b**q
    assert sum(mass) == total
    pivots = nonzero = 0
    overlap = coverage = diffuse = 0
    # All other labels have identically zero indicators and derivatives.
    for x in answers[-1]:
        f = [int(x in a) for a in answers]
        h = Fraction(sum(mass[s] for s in masks if x in hits[s]), total)
        mu = Fraction(sum(mass[s]*f[s] for s in masks), total)
        overlap += mu*mu
        coverage += h
        if h <= Fraction(1, 64):
            diffuse += mu
        energy = one = twice_two = 0
        for i in bits:
            g = [f[s | i] - f[s & ~i] for s in masks]
            assert set(g) <= {0, 1}
            if not any(g):
                continue
            pivots += 1
            d = Fraction(sum(mass[s]*g[s] for s in masks), total)
            assert d <= h
            energy += p*(1-p)*d
            one += p*(1-p)*d*d
            # Coefficients scaled by total, centred coins by b.
            coeff = {j: sum(mass[s]*(g[s | j] - g[s & ~j]) for s in masks)
                     for j in bits if j != i}
            for c in coeff.values():
                assert abs(c) <= total*h
            values = [sum(c*(b*bool(s & j) - 1) for j, c in coeff.items())
                      for s in masks]
            scale = b*total
            a = Fraction(sum(mass[s]*values[s]**2 for s in masks), total*scale**2)
            fourth = Fraction(sum(mass[s]*values[s]**4 for s in masks), total*scale**4)
            assert a == Fraction(sum(mass[s]*g[s]*values[s] for s in masks), total*scale)
            assert a == p*(1-p)*sum(c*c for c in coeff.values())/total**2
            assert a <= d*(1-d)
            assert fourth <= 3*a*a + h*h*a
            assert a**4 <= d**3 * fourth
            assert a*a <= 4*h*d*d
            twice_two += p*(1-p)*a
            nonzero += a > 0
        assert 3*mu*(1-mu) <= energy + 2*one + Fraction(twice_two, 2)
        assert max(0, 3*mu-energy)**2 <= 16*h*mu*mu
    assert 5*diffuse <= 2*p*q
    assert (2+p)**2*(p*q)**2 <= 16*overlap*coverage
    return pivots, nonzero


def check(q, outsiders, order, rng):
    columns = [1 << i for i in range(q)] + outsiders
    masks = range(1 << q)
    fixed = [{i for i in range(q) if not s & (1 << i)} for s in masks]
    answers = [greedy(columns, c, order) for c in fixed]
    jumps = [j for j in masks if j.bit_count() <= 2]
    hits = []
    for s, basis in enumerate(fixed):
        f = answers[s]
        assert len(f) + len(basis) == q
        expected = set().union(*(answers[s | j] for j in jumps))
        assert f <= expected <= answers[-1]

        # Contract the known winners. The still frozen rows are now a basis.
        def rank(a):
            return len(greedy(columns, f, a))

        def least(batch):
            return [min(a, key=order.index) for a in batch]

        def greatest(batch):
            return [max(a, key=order.index) for a in batch]

        got = projected_union(rank, basis, set(order)-f, least, greatest, rng)
        assert got == expected-f
        hits.append(f | got)
    return [moments(q, answers, hits, b) for b in (4, 2)]


if __name__ == '__main__':
    rng = Random(981627)
    trials = 120
    states = pivots = active = 0
    for trial in range(trials):
        q = rng.randint(1, 7)
        outsiders = [rng.randrange(1 << q) for _ in range(rng.randint(1, 2*q))]
        order = list(range(q + len(outsiders)))
        if trial % 3:
            rng.shuffle(order)
        else:
            order = order[q:] + order[:q]
        for count, nonzero in check(q, outsiders, order, rng):
            pivots += count
            active += nonzero
        states += 1 << q
    assert active > 0
    print(trials, 'binary instances,', states, 'release sets,',
          pivots, 'nontrivial derivatives at p=1/4 or 1/2,',
          active, 'with positive first-level energy')
