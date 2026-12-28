"""Independent tests of the two laminar packet passes and path summaries.
Run python3 -B scripts/check_laminar.py. Keys are distinct integer ranks.
The small instances use exact answers in place of the recursive calls.
"""
from random import Random


def take(items, k):
    return sorted(items)[k:]


def path(q, steps):
    full, local, all_items = list(q), [], []
    size = len(q)
    for arrivals, k in steps:
        full = take(full + arrivals, k)
        local = take(local + arrivals, k)
        all_items.extend(arrivals)
        size += len(arrivals)-k
    removed = list(set(all_items)-set(local))
    slots = size-len(local)
    assert 0 <= slots <= len(q)
    drops = len(q)+len(removed)-slots
    assert sorted(local + take(q+removed, drops)) == full


def check(nodes, high):
    # Each child is consumed exactly once.
    states, witness = [], {}
    n = d = m = u = 0
    for children, arrivals, k in nodes:
        big, small = [], []
        for child in children:
            b, s = states[child]
            big.extend(b)
            small.extend(s)
        n += len(arrivals)
        d += k
        big.extend(arrivals)
        tail = []
        for start in range(0, len(arrivals), 16):
            w = sorted(arrivals[start:start+16])
            if len(w) < 16:
                tail.extend(w)
                continue
            m += 1
            if high:
                small.append(w[11])
                witness[w[11]] = w[11:]
            else:
                small.append(w[4])
                witness[w[4]] = w[:5]
                tail.extend(w[:4])
        if not high:
            for start in range(0, len(tail), 12):
                small.append(min(tail[start:start+12]))
                u += 1
        j = (k+11)//12 if high else k//12
        assert k <= len(big) and (high or j <= len(small))
        big, small = take(big, k), take(small, j)
        # Check every threshold via order statistics of the sorted outputs.
        if high:
            assert all(i*12 <= len(big) and big[i*12-1] <= t
                       for i, t in enumerate(small, 1))
        else:
            assert all(i//12 < len(small) and small[i//12] <= t
                       for i, t in enumerate(big))
        states.append((big, small))
    big, small = map(set, states[-1])
    marked = [x for t, group in witness.items() if (t in small) == high
              for x in group]
    assert len(set(marked)) == len(marked)
    assert all((x in big) == high for x in marked)
    if (2*d <= n if high else 2*d >= n):
        assert 48*(len(marked)-m-u+17*len(nodes)) >= n


def main():
    rng = Random(8401)
    for _ in range(3000):
        items = list(range(150))
        rng.shuffle(items)
        q = items[:rng.randrange(51)]
        lo = size = len(q)
        steps = []
        while lo < len(items):
            hi = min(len(items), lo+rng.randrange(1, 31))
            size += hi-lo
            k = rng.randrange(size+1)
            steps.append((items[lo:hi], k))
            size -= k
            lo = hi
        path(q, steps)
    for _ in range(1500):
        count = rng.randrange(1, 24)
        children = [[] for _ in range(count)]
        for i in range(count-1):
            children[rng.randrange(i+1, count)].append(i)
        sizes = [rng.randrange(129) for _ in children]
        items = list(range(sum(sizes)))
        rng.shuffle(items)
        nodes, out = [], []
        lo = 0
        for cs, x in zip(children, sizes):
            size = x + sum(out[i] for i in cs)
            k = rng.randrange(size+1)
            nodes.append((cs, items[lo:lo+x], k))
            out.append(size-k)
            lo += x
        for high in [True, False]:
            check(nodes, high)
    print('3000 path summaries and both passes on 1500 trees passed')


if __name__ == '__main__':
    main()
