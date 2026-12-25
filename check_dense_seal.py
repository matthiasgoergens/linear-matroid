"""Exercise sparse degree decoding on arbitrary forward bipartite graphs."""
from itertools import combinations
from random import Random

from check_seal import parts


def trial(rng):
    # 5 winners and 5 outsiders. Give every closed block both kinds.
    r = range(5)
    t = rng.randint(1, 3)
    block = []
    for side in range(2):
        v = list(range(t)) + rng.choices(range(t+1), k=5-t)
        rng.shuffle(v)
        block.extend(v)
    pairs = [(x,y) for x in r for y in range(5,10)]
    edge_rate = rng.choice([.38,.65,.9])
    edges = [e for e in pairs if block[e[0]] <= block[e[1]] and rng.random() < edge_rate]
    rng.shuffle(edges)
    closed = [{x for x in range(10) if block[x] == i} for i in range(t)]
    for U in closed:
        for x,y in pairs:
            if x in U and y in U and (x,y) not in edges:
                if not any(x in P and y in P for P in parts(U, edges)[0]):
                    edges.append((x,y))
    rate = rng.choice([.25,.55,.75])
    S = {x for x in range(10) if rng.random() < rate and block[x] < t}
    forest = []
    for U in closed:
        adj = {x: {y for y in U if (min(x,y), max(x,y)) in edges} for x in U}
        for x in U:
            if not (S & adj[x]):
                S.add(rng.choice(sorted(adj[x])))
        orig = len(parts(S & U, edges)[0])
        before = len(S)
        while True:
            comps, tree = parts(S & U, edges)
            if len(comps) == 1:
                forest += tree
                break
            owner = {x:i for i,P in enumerate(comps) for x in P}
            for x in U-S:
                owner[x] = owner[min(adj[x] & S)]
            a,b = next((a,b) for a in U for b in adj[a] if owner[a] != owner[b])
            S.update([a,b])
        assert len(S)-before <= 2*(orig-1)

    def degrees(F):
        return tuple(sum(x in e for e in F) for x in sorted(S))
    vec = degrees(forest)
    inside = [e for e in edges if set(e) <= S]
    order = sorted(range(t), key=lambda i:min(closed[i]&S))
    decoded = 0
    for F in combinations(inside, len(forest)):
        if degrees(F) != vec:
            continue
        trees, keep = parts(S, F)
        if len(keep) != len(F):
            continue
        which = {x:i for i,T in zip(order, sorted(trees, key=min)) for x in T}
        forecast = [min((which[y] for z,y in edges if z==x and y in S), default=t)
                    for x in r]
        assert forecast == block[:5]
        for y in range(5,10):
            incoming = {forecast[x] for x,v in edges if y == v}
            crossing = {i for i in incoming if i < block[y]}
            if crossing:
                assert max(crossing) in sorted(incoming)[-2:]
        decoded += 1
    assert decoded
    return decoded, len(S) < sum(map(len, closed))


if __name__ == '__main__':
    rng = Random(6621)
    results = [trial(rng) for _ in range(3000)]
    print(len(results), 'graphs,', sum(n for n,_ in results), 'forests,',
          sum(s for _,s in results), 'strict reductions')
