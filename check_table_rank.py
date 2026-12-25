"""Finite checks of TABLE_RANK.md. No simulation of the full recursion."""
from itertools import product
from random import Random


def check_edges():
    count = 0
    for l in range(2, 13):
        def bits(a):
            return [int(a < j) for j in range(1, l+1)]
        for i, a, b, right in product(range(1,l),range(l+1),range(l+1),(True,False)):
            x, y = bits(a), bits(b)
            j = i-1 if right else i
            legal = all(x[t] == y[t] for t in range(l) if t != j)
            legal &= y[j] >= x[j] if right else y[j] <= x[j]
            assert legal == (a == b or (a == i and b == i+(-1 if right else 1)))
            if legal:
                cost = y[j]-x[j] if right else x[i]-x[i-1]-(x[j]-y[j])
                assert cost == (a != b if right else a == b == i)
            count += 1
    return count


def test(rng):
    # Three factors on a path, masks use the two global bit positions.
    masks = [1, 3, 2]
    T = 16
    L = 4*(T+1)
    states = range(4)
    original = [0]*4
    sample = [0]*4
    stream, tables = [], []
    for v, mask in enumerate(masks):
        n = rng.randint(100, 800)
        unary = [rng.randint(-2000, 4000) for _ in range(2)]
        # A sufficiently negative cross term keeps all original prefixes
        # submodular, even if the increments consume slack.
        costs = [sum(c for i,c in enumerate(unary) if s & mask & (1<<i))
                 - (n if s & mask == 3 else 0) for s in states]
        rounded = [costs[s]//8-L*bin(s & mask).count('1')**2 for s in states]
        tables.append((costs,rounded))
        for s in states:
            original[s] += costs[s]
            sample[s] += rounded[s]
        types = [h for h in product((0,1),repeat=4)
                 if all(h[s] == h[s & mask] and h[s] >= h[s|t]
                        for s in states for t in states)]
        stream.extend((v,rng.choice(types)) for _ in range(n))
    rng.shuffle(stream)
    exact0, approx0 = min(original), min(sample)
    prev, actual, marks = {}, set(), set()
    cert = 0
    for i,(v,h) in enumerate(stream):
        path = prev.setdefault((v,h), [])
        costs,rounded = tables[v]
        if len(path)%8 == 0:
            assert all((a|b)==b for a in states if original[a]==min(original)
                       for b in states if sample[b]==min(sample))
            before = min(sample)
            for s in states:
                sample[s] += h[s]
                rounded[s] += h[s]
            assert rounded[1]+rounded[2] >= rounded[0]+rounded[3]
            if min(sample)>before:
                cert += 1
                marks.update(path[-7:])
                marks.add(i)
        before = min(original)
        for s in states:
            original[s] += h[s]
            costs[s] += h[s]
        assert costs[1]+costs[2] >= costs[0]+costs[3]
        if min(original)>before:
            actual.add(i)
        path.append(i)
    assert marks <= actual
    assert len(actual) == min(original)-exact0
    assert cert == min(sample)-approx0
    assert 8*cert <= len(marks)+7*len(prev)
    assert len(actual) <= 8*cert + 16*len(masks)*(T+1+4*L)
    return len(marks), len(actual)


if __name__ == '__main__':
    rng = Random(28046)
    print(check_edges(), 'transfer checks')
    runs = [test(rng) for _ in range(100)]
    print(len(runs), 'table samples,', sum(a for a,b in runs),
          'certified of', sum(b for a,b in runs), 'winners')
