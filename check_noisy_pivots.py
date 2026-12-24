"""Check the noisy predictor, including its intermediate minors and exact repair."""
from collections import Counter
from random import Random
from chain_pivots import layers
from check_batch_repair import scan, vamos
from check_boundary import greedy
from check_repair import repair
from noisy_pivots import predict


def check(order, pred, color, rank, stride, rng, stats, block=0):
    pos = {x: i for i, x in enumerate(order)}
    ground = set(order)
    groups, packets = layers(ground, pred, color)
    g = scan(rank, frozenset(), order)
    target = set()
    remaining = set(order)
    while remaining:
        packet = packets[next(iter(remaining))]
        seq = sorted(packet, key=pos.get)
        end = min(range(len(seq)+1), key=lambda i: len(set(seq[:i]) ^ (packet & g)))
        target.update(seq[:end])
        remaining -= packet
    fixed = set()
    def truth(items):
        return scan(rank, frozenset(fixed), sorted(items, key=pos.get))
    def trace(j, live, parts, before, winning, yes, no):
        y = truth(live)
        for x, a in before.items():
            assert a == {z for z in live if pos[z] < pos[x]}
        assert winning == y & before.keys()
        retired = yes | no
        rest = live-retired
        old = len((fixed | y) ^ target)
        fresh = len((yes ^ (y & retired)) - (y ^ target))
        fixed.update(yes)
        new = truth(rest)
        assert len(new ^ (y & rest)) <= len(yes ^ (y & retired))
        assert len((fixed | new) ^ target) <= old + 2*fresh
        stats['stages'] += 1
        stats['propagated changes'] += len(new ^ (y & rest))
    calls = []
    def cheaper(x, y):
        calls.append(1)
        return pos[x] < pos[y]
    guess = predict(pred, color, rank, cheaper, rng, stride, trace, block)
    assert guess == fixed
    if g == target:
        assert guess == g
    stats['cases'] += 1
    stats['imperfect packets'] += int(g != target)
    stats['wrong predictions'] += int(g != guess)
    stats['comparisons'] += len(calls)
    height = 0
    while 2 ** (2 ** height) < 2 * (len(order)-1).bit_length():
        height += 1
    assert repair(rank, order, guess, height, rng) == g


if __name__ == '__main__':
    rng = Random(812)
    stats = Counter()
    for i in range(1000):
        n = 8 if i%5 == 0 else rng.randrange(3, 28)
        cols = [rng.getrandbits(rng.randrange(n+1)) for _ in range(n)]
        order = rng.sample(range(n), n)
        pred = {}
        prob = rng.random()**3
        for j, x in enumerate(order):
            earlier = {y for y in order[:j] if rng.random() < prob}
            pred[x] = earlier.union(*(pred[y] for y in earlier))
        color = {x: rng.randrange(1+i%3) for x in order}
        rank = vamos if i%5 == 0 else lambda s: len(greedy(cols, (), s))
        check(order, pred, color, rank, 1+i%3, rng, stats)
        check(order, pred, color, rank, 1, Random(i), stats, 1+i%2)
    print('binary and Vamos', dict(stats))
    stats = Counter()
    for i in range(50):
        pred, order = {}, []
        for size in rng.sample([1,2,4,8,16,32,64], 7):
            batch = list(range(len(order), len(order)+size))
            rng.shuffle(batch)
            pred.update({x: set(order) for x in batch})
            order.extend(batch)
        # Uniform except for a few hidden loops.
        loops = set(rng.sample(order, i%8))
        rank = lambda s: min(60, len(s-loops))
        check(order, pred, dict.fromkeys(order, 0), rank, 1+i%3, rng, stats)
        check(order, pred, dict.fromkeys(order, 0), rank, 1, Random(i), stats, 2)
    print('multiscale', dict(stats))
