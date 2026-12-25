"""Numerical checks of the interval-dependent drift and diagonal energy bound."""
import numpy as np

rng = np.random.default_rng(61)


def features(x, prior, p, q):
    y = x-prior@x
    c = y.T @ (prior[:, None]*y)
    vals, vec = np.linalg.eigh(c)
    vals = np.maximum(vals, 0)
    low, high = 4.**p, 4.**(q+1)
    capped = np.clip(vals, low, high)
    slope = np.log(capped/high)
    potential = (vals*slope - capped + low).sum()
    grad = (vec*slope) @ vec.T
    assert -np.trace(c)*(q+1-p)*np.log(4)-1e-10 <= potential <= 1e-10
    ramps = []
    for j in range(p, q+1):
        d = 2.**j
        r = np.clip(np.sqrt(vals)-d, 0, d)
        assert np.allclose(r, np.clip(np.sqrt(capped)-d, 0, d))
        ramps.append((vec*r) @ vec.T)
    return c, potential, grad, np.array(ramps)


def trial(n, m):
    x = rng.integers(0, 2, size=(m, n))
    x[:, -1] = x[:, 0]
    prior = rng.dirichlet(np.full(m, .3))
    p = int(rng.integers(-10, 0))
    q = int(rng.integers(p, 2))
    c, f, grad, ramps = features(x, prior, p, q)
    drift = gain = 0.
    for signal in rng.dirichlet([.1, .2, .3], m).T:
        joint = prior*signal
        prob = joint.sum()
        later, g, _, new = features(x, joint/prob, p, q)
        movement = np.sum((ramps-new)**2)
        assert movement <= g-f-np.sum(grad*(later-c))+1e-8
        gain += prob*(g-f)
        drift += prob*movement
    assert drift <= gain+1e-8
    e = np.sum(ramps**2, axis=2)
    peak = 4.**np.arange(p, q+1)[:, None]
    # Use actual interval energy as W and no row exclusion.
    w = e.sum()
    if w < 1e-12:
        return 0
    c1 = 2.**-int(rng.choice([20, 26, 34, 44]))
    z = 1
    best = None
    while (peak/(4*z**16)).sum()*n >= c1*w/z:
        a = peak/(4*z**16)
        if np.sum(a*(e >= 4*a)) >= c1*w/z:
            best = z
        z *= 2
    assert best is not None
    assert e[e < peak/best**16].sum() <= 4*2**16*c1*w/best+1e-10
    return best


if __name__ == '__main__':
    from collections import Counter
    print('500 interval checks, chosen ratios', Counter(
        trial(rng.integers(6, 25), rng.integers(3, 50)) for _ in range(500)))
