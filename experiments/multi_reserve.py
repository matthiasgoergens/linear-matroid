"""Test MULTI_RESERVE.md on the timed paths and on long input sequences."""


def place(pair, base, layers, r):
    """Place one mark in the first accepting layer. Return the other."""
    for i in range(len(layers)+1):
        if i == len(layers):
            layers.append(set())
        T = base | layers[i]
        for take,book in (pair,pair[::-1]):
            if r(T | {take}) > r(T):
                layers[i].add(take)
                return book
    raise AssertionError('both marks are loops')


def check_layers(layers, base, r, n):
    todo = n
    for i,layer in enumerate(layers):
        assert r(base | layer)-r(base) == len(layer)
        assert (1 << i)*todo <= n
        todo -= len(layer)
        assert todo <= len(layer)
    assert todo == 0


def check(tests, base, D, L, r):
    """Tests in reverse order, already filtered to live tests."""
    for mode in ('two','whole','layers'):
        booked, layers, paths = set(), [], []
        for x,T in tests:
            pre = T | booked
            if r(pre | {x}) == r(pre):
                assert mode != 'layers'
                continue
            path = [x]
            while path[-1] in D:
                path.append(min(z for z in L[path[-1]] if r(pre | {z}) > r(pre)))
            assert not set(path) & pre
            paths.append(path)
            pair = (path[1],path[-1])
            if mode == 'layers':
                booked.add(place(pair,base,layers,r))
            elif mode == 'two':
                booked.update(pair)
            else:
                booked.update(path)
        gain = r(base | booked)-r(base)
        assert len(tests) <= gain
        if mode == 'layers':
            assert gain == len(tests) == len(paths)
            check_layers(layers,base,r,len(tests))
        elif mode == 'two':
            assert gain <= 2*len(paths)


def tournament(k):
    # Stress-test the placement rule alone in the free matroid.
    survivors = list(range(1 << k))
    layers = []
    while len(survivors) > 1:
        nxt = []
        for i in range(0,len(survivors),2):
            pair = survivors[i:i+2]
            booked = place(pair,set(),layers,len)
            nxt.append(next(z for z in pair if z != booked))
        survivors = nxt
    check_layers(layers,set(),len,(1 << k)-1)
    assert [len(layer) for layer in layers] == [1 << i for i in reversed(range(k))]
    print((1 << k)-1, 'pairs, layer sizes', [len(layer) for layer in layers])


if __name__ == '__main__':
    tournament(10)
