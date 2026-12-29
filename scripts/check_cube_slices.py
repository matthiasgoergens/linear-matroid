"""Changing matchings in a single binary representation."""
from check_refinement_history import scan


def build(k, d, m, menu):
    assert k >= 4 and k & (k-1) == 0
    count = k**d
    width = k.bit_length()-1
    steps = [[] for _ in range(width*d)]
    for j in range(d):
        gap = k**(d-j-1)
        for i in range(count):
            if any(i//k**a % k in (0,k-1) for a in range(d-j,d)):
                continue
            a = i//gap % k
            if a:
                level = (j+1)*width-(a & -a).bit_length()
                steps[level].append((i-gap,i))

    qs = [[m]*count]
    for step in steps:
        q = qs[-1].copy()
        for x,y in step:
            q[x] += m//2
            q[y] -= m//2
        qs.append(q)

    cols = [1 << i if i%(2*m)<qs[-1][i//(2*m)] else 0
            for i in range(2*m*count)]
    for level in reversed(range(len(steps))):
        j = level//width
        if level%width == width-1:
            for i in range(count):
                if any(i//k**a % k in (0,k-1) for a in range(d-j-1,d)):
                    continue
                for start in (2*m*i,2*m*i+m):
                    pairs = menu[j]
                    old = cols[start:start+m]
                    for t,(v,w) in enumerate(pairs):
                        cols[start+t] = old[v]
                        cols[start+t+m//2] = old[v] ^ old[w]
        for x,y in steps[level]:
            for t in range(m//2):
                cols[2*m*y+qs[level+1][y]+t] ^= cols[2*m*x+qs[level][x]+t]
        if level%width == 0:
            for i in range(count):
                if any(i//k**a % k in (0,k-1) for a in range(d-j,d)):
                    continue
                for start in (2*m*i,2*m*i+m):
                    pairs = menu[j]
                    old = cols[start:start+m]
                    for t,(v,w) in enumerate(pairs):
                        cols[start+v] = old[t]
                        cols[start+w] = old[t] ^ old[t+m//2]
    return cols,qs


def verify(k,d,adaptive=False):
    m = 4 if adaptive else 1 << d
    if adaptive:
        from check_packet_energy import orders
        menu = [[(0,1),(2,3)],[(0,2),(1,3)],[(0,3),(1,2)]]
        assert d == len(menu)
        perms = list(orders(list(range(m))))
        for pi in perms:
            second = sorted([tuple(sorted(pi[2*a:2*a+2])) for a in range(2)])
            assert second in menu[1:]
    else:
        menu = [[(v,v^(1<<j)) for v in range(m) if not v & (1<<j)] for j in range(d)]
        perms = [[v^seed for v in range(m)] for seed in range(m)]
    cols,qs = build(k,d,m,menu)
    n = len(cols)
    width = k.bit_length()-1
    for level,q in enumerate(qs):
        size = n >> level
        for start in range(0,n,size):
            for pi in perms:
                order,expected = [],set()
                for i in reversed(range(start//(2*m),(start+size)//(2*m))):
                    prior = [j for j in range(d) if i//k**(d-1-j)%k in (0,k-1)]
                    j = min(prior+[level//width])
                    for half in range(2):
                        for v in pi:
                            x = 2*m*i+half*m+v
                            order.append(x)
                            r = q[i]-half*m
                            if r >= m or (r == m//2 and any(v in pair and v == min(pair,key=pi.index) for pair in menu[j])):
                                expected.add(x)
                assert scan(cols,order,start,start+size) == expected,(level,start,pi)
    print(f'{k=} {d=} {n=} all {len(qs)} frontiers and {len(perms)} orders passed')


if __name__ == '__main__':
    verify(4,2)
    verify(4,3)
    verify(8,2)
    verify(4,3,True)
