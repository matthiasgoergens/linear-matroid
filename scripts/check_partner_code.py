"""Exact encoder/decoder for the lifetime forest. Small instances only."""
from fractions import Fraction as F
from functools import cache
from itertools import permutations, combinations
from math import factorial
from random import Random
from check_batch_repair import vamos
from check_boundary import greedy


class Components:
    def __init__(self, labels):
        self.id = {x:x for x in labels}

    def connect(self, x, y):
        a,b = self.id[x],self.id[y]
        if a == b:
            return False
        for k in self.id:
            if self.id[k] == b:
                self.id[k] = a
        return True


def experiment(n, rank, orders):
    H = (n-1).bit_length()
    labels = tuple(range(n))
    ranks = [rank({i for i in labels if s >> i & 1}) for s in range(1 << n)]

    @cache
    def scales(before, block):
        # Equal shifts. The rank increment of i changes exactly at j.
        result = {}
        for x,y in combinations(sorted(block),2):
            a,b = 1 << x,1 << y
            others = block-{x,y}
            m = len(others)
            mass = 0
            for k in range(m+1):
                for s in combinations(others,k):
                    t = before + sum(1 << i for i in s)
                    if ranks[t+a]+ranks[t+b] > ranks[t]+ranks[t+a+b]:
                        mass += factorial(k)*factorial(m-k)
            if mass:
                j = 0
                while mass << j < factorial(m+1):
                    j += 1
                if j < H:
                    result[x,y] = j
        return result

    def replay(order=None, chosen=None, stream=None):
        # Three modes: collect offers, write decisions, read decisions.
        collect = order is not None and chosen is None
        encode = chosen is not None
        seen, links, offers = {}, {}, []
        parts = [frozenset(labels)]
        tokens = []
        mass = F(1)
        for depth in range(H):
            before = 0
            new = []
            start = 0
            for block in parts:
                size = len(block)
                if not size:
                    new.extend([block,block])
                    continue
                if order is not None:
                    left = frozenset(order[start:start+(size+1)//2])
                start += size
                for edge,j in scales(before, block).items():
                    if j >= seen.get(edge,H):
                        continue
                    seen[edge] = j
                    key = edge,j,depth
                    if collect:
                        offers.append(key)
                        continue
                    flag = key in chosen if encode else next(stream)
                    tokens.append(flag)
                    prob = F(1,2**(5*j+1))
                    mass *= prob if flag else 1-prob
                    if flag:
                        split = chosen[key] if encode else next(stream)
                        assert depth <= split < H
                        tokens.append(split)
                        mass /= 2**(H-split)
                        links[edge] = split
                if not collect:
                    adj = {x:[] for x in block}
                    for (x,y),level in links.items():
                        if x in block and y in block:
                            assert depth <= level
                            adj[x].append((y,depth==level))
                            adj[y].append((x,depth==level))
                    bits = {}
                    for x in sorted(block):
                        if x in bits:
                            continue
                        bits[x] = (x in left) if encode else next(stream)
                        tokens.append(bits[x])
                        mass /= 2
                        stack = [x]
                        while stack:
                            u = stack.pop()
                            for v,flip in adj[u]:
                                if v not in bits:
                                    bits[v] = bits[u]^flip
                                    stack.append(v)
                    decoded = frozenset(x for x in bits if bits[x])
                    if encode:
                        assert decoded == left
                    left = decoded
                new.extend([left,block-left])
                before += sum(1 << x for x in block)
            parts = new
        if collect:
            pos = {next(iter(s)):k for k,s in enumerate(parts) if s}
            return [(H-(pos[x]^pos[y]).bit_length(),((x,y),j,d))
                    for (x,y),j,d in offers]
        return tuple(x for s in parts for x in s), tokens, mass

    kraft = F(0)
    count = late = 0
    for order in orders:
        offers = replay(order)
        values = sorted(((s+1-d-j,s,(e,j,d)) for s,(e,j,d) in offers), reverse=True)
        forest = Components(labels)
        chosen = {}
        saving = 0
        for value,s,key in values:
            if value > 0 and forest.connect(*key[0]):
                chosen[key] = s
                saving += value
                late += key[2] > 0
        bill = 0
        for k in range(1,H+1):
            graph = Components(labels)
            for value,_,key in values:
                if value >= k:
                    graph.connect(*key[0])
            bill += len(set(graph.id.values()))
        assert bill == n*H-saving
        result, tokens, mass = replay(order,chosen)
        stream = iter(tokens)
        assert replay(stream=stream) == (order,tokens,mass)
        assert next(stream,None) is None
        assert result == order
        kraft += mass
        count += 1
    assert kraft <= 1
    return count,late


if __name__ == '__main__':
    rng = Random(50)
    examples = [experiment(8,vamos,permutations(range(8)))]
    for _ in range(5):
        cols = [rng.randrange(8) for _ in range(6)]
        examples.append(experiment(6,lambda s: len(greedy(cols, (), s)),permutations(range(6))))
    print(sum(a for a,b in examples), 'orders,', sum(b for a,b in examples),
          'selected offers after the root')
