"""Exercise guarded retirements on binary matroids with known clean blocks."""
import random
from collections import Counter


def greedy(cols, order):
    pivots, answer = {}, set()
    for x in order:
        v = cols[x]
        while v:
            j = v.bit_length()-1
            if j not in pivots:
                pivots[j] = v
                answer.add(x)
                break
            v ^= pivots[j]
    return answer


def check(cols, order, blocks, noise, stats):
    pos = {x: i for i,x in enumerate(order)}
    truth = greedy(cols, order)
    ground = set(order)
    clean = ground-noise
    # Check the two hypotheses independently at the original optimum.
    # The first r labels form an identity basis in these generated inputs.
    assert truth == set(range(len(truth)))
    winners = [truth,ground-truth]
    for b in blocks:
        for side in (0,1):
            losers = clean.intersection(b)-winners[side]
            if not losers:
                continue
            gap = min((-1)**side*pos[x] for x in losers)
            for x in clean & winners[side]:
                edge = any((cols[x] & cols[y]) for y in losers)
                if x in b or edge:
                    assert (-1)**side*pos[x] < gap
    past, active = [], list(map(list,blocks))
    bad = set()
    for i in range(1000):
        m = sum(map(len,active))
        if not any(len(b) >= 16 for b in active):
            return
        totals = []
        for side in (0,1):
            pieces = [a for a,_,_ in past]
            for b in active:
                a = len(b)//16
                parts = [b[:a], b[a:2*a], b[2*a:len(b)-2*a], b[len(b)-2*a:len(b)-a], b[len(b)-a:]]
                pieces.extend(p for p in parts if p)
            stamp = {x: min((-1)**side * pos[y] for y in part) for part in pieces for x in part}
            proxy = sorted(ground,key=lambda x: (stamp[x],x))
            win = greedy(cols,proxy) if not side else ground-greedy(cols,reversed(proxy))
            # Restrict the proxy order and force the exceptional labels correctly.
            seq = list(noise & truth)+[x for x in (proxy[::-1] if side else proxy) if x in clean]+list(noise-truth)
            projected = greedy(cols,seq)
            cleanwin = (ground-projected if side else projected) & clean
            assert len((win & clean) ^ cleanwin) <= len(noise)
            for part,tag,good in past:
                if good and tag != side:
                    assert not (set(part) & cleanwin)
            totals.append([len(win.intersection(b)) for b in active])
        old = len(bad)
        assert m <= sum(map(sum,totals))+old+4*len(noise)
        for j,b in enumerate(active):
            h = len(b)//16
            if not h:
                continue
            side = int(totals[1][j] > totals[0][j])
            if 4*totals[side][j] < len(b):
                continue
            seq = b[::-1] if side else b
            good = (set(seq[:2*h]) & clean) <= winners[side] and bool(set(seq[h:2*h]) & clean)
            if not good:
                bad.update(seq[:h])
            past.append((seq[:h],side,good))
            active[j] = b[:-h] if side else b[h:]
            stats['pieces'] += 1
        new = sum(map(len,active))
        assert len(bad)-old <= 6*len(noise)
        assert 48*new <= 47*m+45*len(blocks)+2*old+8*len(noise)
        stats['rounds'] += 1
        stats['bad labels'] += len(bad)-old
        if new == m:
            return
    raise AssertionError('unexpected round count')


if __name__ == '__main__':
    rng = random.Random(7351)
    stats = Counter()
    for trial in range(240):
        r = rng.randrange(32,129)
        g = rng.randrange(1,6)
        blocks = [set() for _ in range(g)]
        cols = [1 << j for j in range(r)]
        order = rng.sample(range(2*r),2*r)
        pos = {x:i for i,x in enumerate(order)}
        noise = set(rng.sample(order,rng.randrange(r+1)))
        gaps = [r]+[rng.randrange(2*r) for _ in range(g-1)]
        own = {}
        for x in order:
            options = [j for j,u in enumerate(gaps) if (x < r) == (pos[x] < u)]
            if not options:
                noise.add(x)
            own[x] = rng.choice(options) if x not in noise else rng.randrange(g)
            blocks[own[x]].add(x)
        for y in range(r,2*r):
            cols.append(sum(1<<x for x in range(r) if pos[x]<pos[y] and (
                x in noise or y in noise or
                (pos[x] < gaps[own[y]] and gaps[own[x]] <= pos[y])) and rng.randrange(2)))
        check(cols,order,[sorted(b,key=pos.get) for b in blocks],noise,stats)
    print(stats)
