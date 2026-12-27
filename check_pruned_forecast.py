"""Exact forward-decoder mass on one fixed target, summing over reverse reveals."""
from fractions import Fraction
from itertools import permutations
from check_circuit_birth import binary


def bits(a):
    while a:
        yield a & -a
        a &= a-1


def audit(paths, rank):
    n = len(paths)
    full = (1 << n)-1
    masks = range(full+1)
    r = [rank({i for i in range(n) if s >> i & 1}) for s in masks]
    labels = dict(zip(bits(full), paths))
    g = 0
    a = 0
    for x in sorted(labels, key=labels.get):
        if r[a | x] > r[a]:
            g |= x
        a |= x

    levels = {}
    cap = {}
    for d in range(max(map(len, paths))+1):
        blocks = {}
        for x, p in labels.items():
            blocks[p[:d]] = blocks.get(p[:d], 0) | x
        blocks = [blocks[p] for p in sorted(blocks)]
        active = sum(x for x, p in labels.items() if len(p) >= d)
        loss = 0
        for s in masks:
            a = 0
            for b in blocks:
                if b & active:
                    loss += (s & b).bit_count()+r[a | b]+r[a]-2*r[a | (s & b)]
                else:
                    assert r[a | (g & b)] == r[a | b] == r[a]+(g & b).bit_count()
                a |= b
        cap[d] = 4*loss // (full+1)
        levels[d] = active, blocks

    mass = [Fraction(1)]
    worst = [0]
    used = set()
    for t in range(1, full+1):
        d = max([0]+[k for k, (u, _) in levels.items() if (u & t).bit_count() > cap[k]])
        used.add(d)
        active, blocks = levels[d]
        choices = list(bits(active & t))
        counts = dict.fromkeys(choices, 0)
        for s in masks:
            c = ((s & active) | (g & ~active)) & ~t
            for x in choices:
                a = c
                for b in blocks:
                    a |= b & (t ^ x)
                    if r[a | x] == r[a]:
                        break
                counts[x] += bool(b & x)
        assert 2*sum(counts.values()) >= len(choices)*(full+1)
        mass.append(sum(mass[t ^ x]*counts[x]/2**(len(labels[x])-d)
                        for x in choices)/((full+1)*len(choices)))
        worst.append(max(worst[t ^ x]+len(labels[x])-d for x in choices))
        assert mass[t] >= Fraction(1, 2**(t.bit_count()+worst[t]))
    assert worst[-1] <= sum(v for k, v in cap.items() if k)
    return used


if __name__ == '__main__':
    for rank in (lambda s: min(2,len(s)), binary([1,1,2,3,0])):
        for paths in permutations(('0','10','110','111','111')):
            audit(paths, rank)
    # At depth 1 the first block stops. At depth 2 both live blocks
    # have four labels and rank two. Eight live labels suffice there.
    paths = ['0']+['100','101','110','111']*2
    def example(s):
        return sum(min(2, sum(paths[i].startswith(p) for i in s)) for p in ('10','11'))
    used = audit(paths, example)
    assert 2 in used
    print('All checks passed. Depths used on the nine-label example:', sorted(used))
