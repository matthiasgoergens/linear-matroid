"""Small exhaustive checks of the overlapping-block replay pass."""
from itertools import permutations, product
from random import Random
from check_packet_replay import greedy

rng = Random(79531)
X = set(range(7))
orders = list(permutations(X))


def error(order, wins, blocks):
    # Each failing cutoff rejects a suffix. Enumerate unions of suffixes.
    possible = {0}
    for group in blocks:
        rest = [1 << x for x in order if x in group]
        possible = {z | sum(rest[i:]) for z in possible for i in range(len(rest)+1)}
    return min((z ^ sum(1 << x for x in X-wins)).bit_count() for z in possible)


def experiment(trial, reuse):
    groups = [set(rng.sample(sorted(X), 5)) for _ in range(3)]
    cols = [rng.randrange(1, 8) for _ in X]
    truth = rng.choice(orders)
    arcs = [(truth[i],truth[j]) for j in range(7) for i in range(j) if rng.random()<.17]
    pred = {x: {x} for x in X}
    for x in truth:
        for a,b in arcs:
            if b == x:
                pred[x].update(pred[a])
    allowed = [q for q in orders if all(q.index(x)<q.index(y) for x,y in arcs)]
    basis = {q:greedy(q, cols) for q in allowed}
    e = max(error(q, basis[q], groups) for q in allowed)
    active = X - set(rng.sample(truth, trial%3))
    pieces, known = [], []
    release = dict.fromkeys(X, 0)
    w = {x: 2*(1+truth.index(x)) for x in X}
    for group in groups:
        seq = [x for x in truth if x in active & group]
        chunks = [seq[i:i+2] for i in range(0,len(seq),2)]
        pieces.append(chunks)
        for a,b in zip(chunks,chunks[1:]):
            known.extend((x,y) for x in a for y in b)
            for y in b:
                release[y] = max(release[y], w[a[-1]]+1)
    candidates = [q for q in allowed if all(q.index(x)<q.index(y) for x,y in known)]
    checks = blocked = mistakes = 0
    for bits in product((False,True),repeat=len(active)):
        S = {x for x,b in zip(sorted(active),bits) if b}
        t = {y:max(max(release[x], w[x] if x in S else 0) for x in pred[y]) for y in X}
        W = basis[tuple(sorted(allowed[0],key=t.get))]
        pool, omitted = [], set()
        for chunks in pieces:
            waiting = []
            for chunk in chunks:
                now = [x for x in chunk if x in W]
                for i in range(0,len(now)-reuse+1,reuse):
                    if waiting:
                        pool.append(now[i:i+reuse])
                        del waiting[:reuse]
                waiting.extend(now)
            omitted.update(waiting)
        potential = active & W - omitted
        total = count = 0
        for donors in product(*pool):
            rejected = {x for x in potential if any(x in pred[y] and w[x]>t[y] for y in donors)}
            total += len(rejected)
            count += 1
            blocked += len(rejected)
            marks = potential - rejected
            for q in candidates:
                # Check all orders compatible with the measured guards
                # and reproducing the same proxy clocks up to order.
                if not marks:
                    continue
                v = {x:2*(1+q.index(x)) for x in X}
                rel = dict.fromkeys(X,0)
                for chunks in pieces:
                    for a,b in zip(chunks,chunks[1:]):
                        for x in b:
                            rel[x] = max(rel[x], max(v[z] for z in a)+1)
                h = {y:max(max(rel[x],v[x] if x in S else 0) for x in pred[y]) for y in X}
                if any(x in pred[y] and v[x]>h[y] for x in marks for y in donors):
                    continue
                if basis[tuple(sorted(allowed[0], key=h.get))] != W:
                    continue
                raised = {y:max([h[y]]+[v[x] for x in marks & pred[y]]) for y in X}
                splice = tuple(sorted(allowed[0],key=raised.get))
                assert set(donors) <= basis[splice]
                assert not ((marks - basis[q]) & basis[splice])
                checks += 1
                mistakes += len(marks-basis[q])
                assert len(marks-basis[q]) <= 3*reuse*e
        bill = sum(sum(w[x]>t[y] for x in active & pred[y]) for group in pool for y in group)
        assert total*reuse <= count*bill
    return checks, blocked, mistakes


if __name__ == '__main__':
    totals = [0]*3
    for i in range(70):
        totals = [a+b for a,b in zip(totals, experiment(i,1+i%2))]
    print("compatible checks, blocked targets, mistaken marks:", totals)
    assert all(totals)
