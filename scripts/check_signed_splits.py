"""Check signed cancellation by constructing binary columns and scanning each slice."""
from check_refinement_history import scan


def history(k, h):
    """Each chunk of log2(k) binary levels moves one unit along a path."""
    assert k >= 2 and k & (k-1) == 0
    n = 2*k**h
    moves = [[] for _ in range((k.bit_length()-1)*h)]
    step = n//2
    depth = 0
    for _ in range(h):
        step //= k
        for start in range(0, n//2, k*step):
            prefix = start//(k*step)
            if any((prefix//k**i) % k in (0, k-1)
                   for i in range(depth//(k.bit_length()-1))):
                continue
            for suffix in range(step):
                # Boundary j lies between digits j-1 and j. Of the
                # incident boundaries, the even one is processed first.
                for j in range(1, k):
                    left = start + (j-1)*step + suffix
                    right = left + step
                    x = 2*left + (j % 2 == 0 or j == 1)
                    y = 2*right + (j % 2 == 1 and j != k-1)
                    level = (k.bit_length()-1) - (j & -j).bit_length()
                    moves[depth+level].append((x, y))
        depth += k.bit_length()-1
    return n, moves


def check(k, h):
    n, moves = history(k, h)
    masks = [set(range(0, n, 2))]
    touched = set()
    for j, step in enumerate(moves):
        size = n >> j
        nxt = masks[-1].copy()
        for x,y in step:
            assert x//size == y//size and y//(size//2) == x//(size//2)+1
            assert y in nxt and x not in nxt
            nxt.remove(y)
            nxt.add(x)
            touched.update([x,y])
        masks.append(nxt)
    cols = [1 << i if i in masks[-1] else 0 for i in range(n)]
    for step in reversed(moves):
        for x,y in step:
            cols[y] ^= cols[x]
    for j,mask in enumerate(masks):
        size = n >> j
        got = set()
        for lo in range(0,n,size):
            got.update(scan(cols,range(lo+size-1,lo-1,-1),lo,lo+size))
        assert got == mask
    net = len(masks[0] ^ masks[-1])
    total = sum(2*len(step) for step in moves)
    assert net == k**h-(k-2)**h and total == (k-1)*net
    print(f'{k=}, {h=}, {n=}, {total=}, {net=}, distinct={len(touched)}')


if __name__ == '__main__':
    for k, h in [(2,3),(4,3),(8,3),(16,2),(32,2),(64,1)]:
        check(k,h)
