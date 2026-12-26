"""Compare certified segment decisions to explicit greedy on random minors."""
from random import Random
from check_free_merge import binary


def ids(mask):
    while mask:
        i = mask & -mask
        yield i
        mask ^= i


def scan(rank, order, base=0):
    answer = 0
    for x in order:
        if rank[base | x] > rank[base]:
            answer |= x
        base |= x
    return answer


def minor(r, c, live, dual):
    if dual:
        return [x.bit_count()+r[c | (live ^ x)]-r[c | live]
                for x in range(len(r))]
    return [r[c | x]-r[c] for x in range(len(r))]


def profile(r, base, inside, outside):
    return {x: sum(y for y in ids(outside & ~base)
                   if r[(base ^ x) | y] == r[base])
            for x in ids(base & inside)}


def boundaries(xs, edges, initial=0):
    """Return cuts after strict increases of the reverse neighborhood union.
    The two sides of a median partition need no internal ordering.
    """
    if not any(edges.get(x, 0) & ~initial for x in xs):
        return set()
    if len(xs) == 1:
        return {xs[0]}
    m = len(xs)//2
    more = initial
    for x in xs[m:]:
        more |= edges.get(x, 0)
    return boundaries(xs[:m], edges, more) | boundaries(xs[m:], edges, initial)


def check(r, j, live, order, blocks, d):
    g = scan(j, order)
    actual = scan(r, order)
    certified = segments = 0
    for block in blocks:
        outer = live ^ block
        edge = profile(j, g, block, outer)
        local = [x for x in order if block & x]
        cuts = boundaries(local, edge)
        earlier = 0
        chunk = []
        for x in local:
            chunk.append(x)
            if x not in cuts and x != local[-1]:
                continue
            blocked = 0
            for w in ids(g & block & ~earlier):
                blocked |= edge[w]
            h = earlier | (outer & ~blocked)
            end = h | sum(chunk)
            assert j[h] == (h & g).bit_count()
            assert j[end] == (end & g).bit_count()
            marks = scan(r, chunk, h)
            assert not marks & ~actual
            assert marks.bit_count()+d >= (sum(chunk) & g).bit_count()
            assert not certified & marks
            certified |= marks
            earlier |= sum(chunk)
            chunk = []
            segments += 1
    assert actual.bit_count() <= certified.bit_count() + (segments+1)*d
    return bool(certified & ~g), bool(g & ~actual), segments


if __name__ == '__main__':
    rng = Random(10975)
    extra = wrong = parts = 0
    for _ in range(500):
        n = rng.randint(4, 10)
        k = rng.randint(1, n-1)
        cols = [rng.randrange(1 << k) for _ in range(n)]
        j = binary(cols)
        cols[rng.randrange(n)] ^= rng.randrange(1 << k)
        r = binary(cols)
        diff = [x-y for x, y in zip(r, j)]
        d = max(diff)-min(diff)
        for _ in range(12):
            labels = list(ids((1 << n)-1))
            rng.shuffle(labels)
            a = rng.randint(2, n)
            live, c = sum(labels[:a]), sum(labels[a:rng.randint(a, n)])
            order = labels[:a]
            blocks = [0]*rng.randint(1, a)
            for x in order:
                blocks[rng.randrange(len(blocks))] |= x
            for dual in (False, True):
                e, w, s = check(minor(r, c, live, dual), minor(j, c, live, dual),
                                live, order, blocks, d)
                extra += e
                wrong += w
                parts += s
    print('12000 scans,', parts, 'segments,', extra, 'with marks outside proxy,',
          wrong, 'with incorrect proxy winners')
