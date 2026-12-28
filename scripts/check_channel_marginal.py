"""Regression checks for CHANNEL_MARGINAL.md. Requires NumPy."""
from itertools import product

import numpy as np


def xlogx(x):
    return x*np.log(np.maximum(x, 1e-300))


def evaluate(bits, prob, top):
    centered = bits - prob @ bits
    c = centered.T @ (prob[:, None]*centered)
    v = c.diagonal()
    eig, u = np.linalg.eigh(c)
    eig = np.maximum(eig, 0.)
    gap = xlogx(eig).sum() - xlogx(v).sum()
    lower = 2.**-36
    upper = 4.**top

    def f(x):
        clip = np.clip(x, lower, upper)
        return x*np.log(clip/upper)-clip+lower

    clipped = f(eig).sum()-f(v).sum()
    assert -1e-9 <= clipped <= gap+1e-9
    w = np.sum(c*c, axis=1)
    budget = 0.
    ramps = []
    for j in range(-18, 5):
        a = 4.**j
        r = np.clip(np.sqrt(eig)-2.**j, 0, 2.**j)
        e = (u*u) @ (r*r)
        assert np.all((a+v)**2*e <= 4*a*w+1e-9)
        budget += np.sum(e*np.log(16*a/np.maximum(e, 1e-300)))
        if j < top:
            ramps.append((u*r) @ u.T)
    assert gap <= 16*budget+1e-8
    p = prob @ bits
    entropy = -np.sum(xlogx(p)+xlogx(1-p))
    return np.array(ramps), entropy, clipped


def trial(rng):
    bits = rng.integers(0, 2, size=(30, 12))
    bits[:, :3] = bits[:, 3, None]
    prior = rng.dirichlet(np.full(30, .2))
    top = int(rng.integers(0, 4))
    r, ent, gap = evaluate(bits, prior, top)
    scale = 3+np.log(4.**top)
    drift = 0.
    bound = scale*ent-gap
    for likelihood in rng.dirichlet([.4, .2, .3], len(bits)).T:
        joint = likelihood*prior
        p = joint.sum()
        later, entropy, new_gap = evaluate(bits, joint/p, top)
        drift += p*np.sum((later-r)**2)
        bound += p*(new_gap-scale*entropy)
    assert drift <= bound+1e-8


def rare_pair(p):
    # Enumerate the rare prefix, then the four common winner patterns.
    b = (.5-p)/(1-p)
    wins = np.array([[1, 0, 1, 0]] +
                    [[x, 1-x, y, 1-y] for x in (0, 1) for y in (0, 1)])
    masks = np.array([[1, 0, 1, 0]]+[[0, 0, 1, 1]]*4)
    prob = np.array([p]+[(1-p)*b**(x+y)*(1-b)**(2-x-y)
                         for x in (0, 1) for y in (0, 1)])
    assert np.allclose(prob @ wins, .5)
    r = np.array([wins[0]]+[prob[1:] @ wins[1:]/(1-p)]*4)
    assert np.isclose(prob @ np.sum((r-.5)**2, axis=1), p/(1-p))
    for x in (.01, .2, .5, .8, .99):
        posterior = prob.copy()
        posterior[0] = x
        posterior[1:] *= (1-x)/(1-p)
        slack = posterior @ np.sum(masks*wins, axis=1) - (posterior @ masks) @ (posterior @ wins)
        assert np.isclose(slack, x*(1-x)/(1-p))


def same_order(k):
    # Tuples contain the prefix and the proposed winners in one copy.
    options = [({0, 2}, {0, 2})] + [({2, 3}, {i, j}) for i in (0, 1) for j in (2, 3)]
    for choices in product(options, repeat=k):
        prefix = {4*i+x for i, (a, _) in enumerate(choices) for x in a}
        winners = {4*i+x for i, (_, g) in enumerate(choices) for x in g}
        order = sorted(range(4*k), key=lambda x: (x not in prefix, x not in winners, x))
        pair, quota = set(), set()
        y = 0
        for x in order:
            if (x ^ 1) not in pair:
                pair.add(x)
            if len(quota) < 2*k and (x % 4 < 2 or y < k):
                quota.add(x)
                y += int(x % 4 >= 2)
        assert pair == quota == winners


if __name__ == '__main__':
    generator = np.random.default_rng(701)
    for _ in range(300):
        trial(generator)
    for k in range(2, 32):
        rare_pair(2.**-k)
    same_order(5)
    print('300 covariance trials, 30 balanced pair laws, 3125 shared orders')
