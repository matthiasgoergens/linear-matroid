"""Numerical regression tests for CHANNEL_SPECTRAL.md. Requires NumPy."""
import numpy as np

rng = np.random.default_rng(902)
tol = 1e-8


def covariance(rows, weights):
    centered = rows - weights @ rows
    return centered.T @ (weights[:, None]*centered)


def features(c, cut):
    val, vec = np.linalg.eigh(c)
    assert val.min() >= -tol
    val = np.maximum(val, 0)
    clipped = np.clip(val, .01, .6)
    derivative = np.log(clipped/.6)
    trace = (val*derivative - clipped + .01).sum()

    def apply(x):
        return (vec*x) @ vec.T

    s = np.sqrt(val)
    y = []
    for d in 2.**np.arange(-5, 5):
        ramp = apply(np.clip(s-d, 0, d))
        y.append((cut[:, None] <= d)*ramp)
    y = np.hstack(y)
    for d in np.unique(cut):
        take = cut == d
        f = y[take] @ y[take].T
        for gap in (c, c@c/d**2):
            assert np.linalg.eigvalsh(gap[take][:, take]-f).min() >= -tol
        high = apply(val*(s >= 2*d))
        assert np.linalg.eigvalsh(f-high[take][:, take]/16).min() >= -tol
    return trace, apply(derivative), apply(np.sqrt(clipped)), apply(s), y


def sq(x):
    return np.sum(x*x)


def trial(m, count):
    rows = rng.integers(0, 2, size=(count, m))
    rows[:, 1] = rows[:, 0]
    rows[:, -1] = 1-rows[:, 0]
    prior = rng.dirichlet(np.ones(count))
    signal = rng.dirichlet([.15, .2, .5], count)
    cut = 2.**rng.integers(-5, 1, m)
    c = covariance(rows, prior)
    f, df, clip, s, y = features(c, cut)
    gain, drift = 0., 0.
    for chance in signal.T:
        joint = prior*chance
        prob = joint.sum()
        new = covariance(rows, joint/prob)
        g, _, clip2, s2, y2 = features(new, cut)
        assert sq(y2-y) <= sq(s2-s)+tol
        assert sq(clip2-clip) <= g-f-np.sum(df*(new-c))+tol
        gain += prob*(g-f)
        drift += prob*sq(clip2-clip)
    assert drift <= gain+tol
    return drift, gain


if __name__ == '__main__':
    stats = [trial(rng.integers(4, 24), rng.integers(3, 60)) for _ in range(500)]
    print(len(stats), 'priors, total clipped drift and potential gain', np.sum(stats, axis=0))
