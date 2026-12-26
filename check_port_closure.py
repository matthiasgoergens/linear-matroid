"""Compare all single exchanges to routed reachability at every old basis."""
from check_split_width import binary, pins, rng


def verify(r, parent, home):
    n = len(home)
    nodes = len(parent)+1
    cuts = [0]*nodes
    for i,v in enumerate(home):
        cuts[v] |= 1 << i
    for v in reversed(range(1,nodes)):
        cuts[parent[v-1]] |= cuts[v]
    proxy = list(map(min, *pins(r, cuts[1:])))
    count = 0
    for basis, rank in enumerate(r):
        if rank != r[-1] or rank != basis.bit_count():
            continue
        count += 1
        reach = [1 << i for i in range(n+nodes-1)]
        rows = [i for i in range(n) if basis >> i & 1]
        cols = [i for i in range(n) if not basis >> i & 1]
        for i in rows:
            for j in cols:
                if r[basis ^ (1<<i) ^ (1<<j)] != rank:
                    continue
                # Walk the unique path, using one vertex per tree edge.
                a,b = home[i],home[j]
                left,right = [i],[j]
                while a != b:
                    if a > b:
                        left.append(n+a-1)
                        a = parent[a-1]
                    else:
                        right.append(n+b-1)
                        b = parent[b-1]
                route = left + right[::-1]
                for x,y in zip(route,route[1:]):
                    reach[x] |= 1 << y
        for k, mask in enumerate(reach):
            for i in range(len(reach)):
                if reach[i] >> k & 1:
                    reach[i] |= mask
        for i in rows:
            for j in cols:
                assert (proxy[basis ^ (1<<i) ^ (1<<j)] == rank) == bool(reach[i] >> j & 1)
    return count,proxy


if __name__ == '__main__':
    # Long pair, low pair, high pair in increasing price order.
    r = binary([1,2,2,4,4,1])
    count,p = verify(r,[0,1,2],[0,2,3,0,1,3])
    assert r[7] == 2 and p[7] == 3
    for _ in range(500):
        n = rng.randrange(2,9)
        k = rng.randrange(2,7)
        d = rng.randrange(1,n+1)
        r = binary([rng.randrange(1<<d) for i in range(n)])
        cap = rng.randrange(1,d+1)
        count += verify([min(x,cap) for x in r], [rng.randrange(i) for i in range(1,k)],
                        [rng.randrange(k) for i in range(n)])[0]
    print(count, "bases checked for routed exchanges")
