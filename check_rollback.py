"""Exhaustively compare causal and retrospective walks on three stars."""
from itertools import product
from fractions import Fraction as F
from random import Random
from check_trigger_sweep import H, N, delta, decode


def run(law, order):
    counts = [0, 0]

    def step(t, active, prior, hist):
        total = sum(prior.values())
        if not active:
            for x in prior:
                causal = [(i, v, r, p) for i,v,u,r,p in hist if r]
                retro = [(i, u, r, p) for i,v,u,r,p in hist if r]
                # The original walk also checks an old reply at actual
                # time v. Supply its coarsened old/fresh classification.
                causal = [(i,v,1+(x[i]<v-1),p) for i,v,r,p in causal]
                a = decode(x, causal)[0]
                d = decode(x, retro)[0]
                assert d <= a
                counts[0] += a-d
                counts[1] += d
                for i,v,u,r,p in hist:
                    if u > x[i]+1:
                        assert v > x[i]+1 and r == 2 and p < delta
            return
        assert t <= H+1
        for i in order:
            if i not in active:
                continue
            for u in range(1,t+1):
                parts = [{}, {}, {}]
                for x,w in prior.items():
                    parts[(x[i]<u)+(x[i]<u-1)][x] = w
                if F(total-sum(parts[0].values()),total) < delta:
                    continue
                for r, part in enumerate(parts):
                    if part:
                        event = (i,t,u,r,F(sum(part.values()),total))
                        step(t,active-{i} if r else active,part,hist+[event])
                return
        step(t+1,active,prior,hist)
    step(1,set(order),law,[])
    return counts


if __name__ == '__main__':
    rng = Random(27)
    totals = [0,0]
    for _ in range(20):
        law = {x:rng.randint(1,500) for x in product(range(H),repeat=N)}
        for order in (range(N),range(N-1,-1,-1)):
            a,d = run(law, order)
            totals[0] += a
            totals[1] += d
    assert all(totals)
    print('Recovered and residual counts:', totals)
