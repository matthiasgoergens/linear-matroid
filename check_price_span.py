"""Direct quota greedy and monotone density on the fixed-layout obstruction."""
from bisect import bisect_left


def reverse_bits(x, d):
    return int(bin(x)[2:].zfill(d)[::-1], 2)


def lis(seq):
    ends = []
    for v in seq:
        i = bisect_left(ends, v)
        if i == len(ends):
            ends.append(v)
        else:
            ends[i] = v
    return len(ends)


def run(h):
    n = 2*h*4**h
    pairs = []
    def block(l, d, j):
        if d == 2*h:
            return l
        t = 2**(2*h-1-d)
        end = l + 2*t*(2*h-d)
        mid = block(l+t, d+1, 2*j)
        assert block(mid, d+1, 2*j+1) == end-t
        for i in reversed(range(t)):
            pairs.append((-d, reverse_bits(j, d), -i, l+i, end-i-1))
        return end
    assert block(0, 0, 0) == n
    pairs.sort()
    caps = [(l, r, (r-l+1)//2) for _, _, _, l, r in pairs]
    assert len(pairs)*2 == n
    path = [[] for _ in range(n)]
    for i, (l, r, _) in enumerate(caps):
        for x in range(l, r+1):
            path[x].append(i)

    def solve(flip):
        live = [u for _, _, u in caps]
        selected = set()
        for d, _, _, l, r in pairs:
            for x in ((r, l) if flip and -d < h else (l, r)):
                if all(live[j] for j in path[x]):
                    selected.add(x)
                    for j in path[x]:
                        live[j] -= 1
        return selected
    p, q = solve(False), solve(True)
    assert p == {l for _, _, _, l, _ in pairs}
    assert q == {r if -d < h else l for d, _, _, l, r in pairs}
    assert len(p-q) == n//4
    arcs = [(l,r,i) for i,(d,_,_,l,r) in enumerate(pairs) if -d < h]
    if h <= 3:
        # Every tight containing interval starts and ends on selected arcs.
        for a, _, _ in arcs:
            for _, b, _ in arcs:
                points = sorted((x,i) for l,r,i in arcs if a <= l and r <= b
                                for x in (l,r))
                if not points:
                    continue
                for sign in (-1,1):
                    assert h*lis(sign*i for _,i in points) <= 12*(b-a+1)
    print('h', h, 'labels', n, 'forced inversions', len(arcs))


if __name__ == '__main__':
    for height in range(1, 6):
        run(height)
