"""Check the ramp-scale charging argument on small posteriors (NumPy)."""
import numpy as np

rng = np.random.default_rng(775)


def ramps(x, weights):
    y = x - weights @ x
    c = y.T @ (weights[:, None]*y)
    ev, v = np.linalg.eigh(c)
    s = np.sqrt(np.maximum(ev, 0))
    return c, {j: (v*np.clip(s-2.**j, 0, 2.**j)) @ v.T for j in range(-14, 4)}


def trial(n):
    masks = rng.integers(0, 2, (n*2, n))
    masks[:, :n//3] = masks[:, :1]
    p = rng.dirichlet(np.ones(len(masks)))
    c, r = ramps(masks, p)
    likelihood = rng.random(len(p))**(10.**rng.uniform(-9, .3))
    # Sometimes reveal an exact equality across two previously different columns.
    if rng.random() < .4:
        agree = masks[:, 0] == masks[:, -1]
        if agree.any():
            likelihood *= agree
    q = p*likelihood
    new, later = ramps(masks, q/q.sum())
    e = {j: np.sum(y*y, axis=1) for j, y in r.items()}
    energy = sum(row.sum() for row in e.values())
    assert np.trace(c)/16-1e-8 <= energy <= np.trace(c)+1e-8
    assert sum(4.**j*row.sum() for j, row in e.items()) <= np.sum(c*c)+1e-8
    captured = 0
    tests = 0
    charged = 0
    cross = 0
    for z in (1, 2, 4, 8, 16):
        a = {j: 4.**j/(4*z**16) for j in r}
        captured += sum(a[j]*np.count_nonzero(e[j] >= 4*a[j]) for j in r)
        b = rng.uniform(1, 2)
        d = 1/(16*z*z)
        mu = z**4/32
        scale = np.full(n, -99)
        bad = {}
        for j in r:
            x = np.sqrt(e[j]/a[j])
            scale[x >= b] = j
            motion = np.linalg.norm(later[j]-r[j], axis=1)
            bad[j] = (np.abs(x-b) <= d) | (motion > d*np.sqrt(a[j])/4)
        for i in range(n):
            for l in range(i):
                j = max(scale[i], scale[l])
                if j == -99:
                    continue
                delta = np.linalg.norm(new[i]-new[l])
                assert 2.**j*np.linalg.norm(later[j][i]-later[j][l]) <= delta+1e-9
                if delta >= 2*mu*a[j]:
                    continue
                tests += 1
                cross += int(scale[i] != scale[l])
                if bad[j][i] or bad[j][l]:
                    charged += 1
                else:
                    assert scale[i] == scale[l]
                    assert np.linalg.norm(r[j][i]-r[j][l]) <= d*np.sqrt(a[j])+1e-9
    # Every omitted entry at j is below 4**j/16**16.
    omitted = n*sum(4.**j for j in r)/16**16
    assert captured >= (energy-omitted)/(4*2**16)
    return tests, charged, cross


if __name__ == '__main__':
    stats = [trial(rng.integers(9, 26)) for _ in range(300)]
    print('300 posterior changes, close pairs, exceptional pairs and cross-scale pairs:', np.sum(stats, axis=0))
