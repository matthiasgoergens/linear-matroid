"""Build the binary minor with separated cubic rows. Check exact greedy identities."""
from itertools import product
from random import Random
from check_boundary import greedy


def regular(r, cols):
    """Three copies and their transposes, connected only across orientations."""
    c = len(cols)
    h = r+c
    result = [set() for _ in range(3*h)]
    for j in range(3):
        for x, t in enumerate(cols):
            result[j*h+x].update(j*h+b for b in t)
            for b in t:
                result[j*h+c+b].add(j*h+r+x)
            for k in range(3-len(t)):
                result[j*h+x].add(((j+k)%3)*h+r+x)
        for b in range(r):
            for k in range(3-sum(b in t for t in cols)):
                result[j*h+c+b].add(((j+k)%3)*h+b)
    assert all(len(t) == 3 for t in result)
    assert all(sum(i in t for t in result) == 3 for i in range(3*h))
    assert [t & set(range(r)) for t in result[:c]] == cols
    return result


def stretch(rows, cols):
    result, early, image = [], [], []
    new_r = rows + 3*len(cols)
    for j, t in enumerate(cols):
        p,q,r = sorted(t)
        u,v,z = range(rows+3*j,rows+3*j+3)
        a = new_r + len(result)
        result.extend([{p,u,z}, {q,v,z}, {r,u,v}])
        early.extend([z,a,a+1])
        image.append(a+2)
    return new_r, result, early, list(range(rows)) + image


def check(r, matrix, depth, rng):
    c = len(matrix)
    cols = regular(r,[{b for b in range(r) if (a >> b)&1} for a in matrix])
    size = len(cols)
    early = list(range(r,size))
    real = list(range(r)) + list(range(size,size+c))
    for _ in range(depth):
        size, cols, pre, dec = stretch(size,cols)
        early = pre + [dec[i] for i in early]
        real = [dec[i] for i in real]
    pairs = [(a,b) for t in cols for a in t for b in t if a < b]
    assert len(set(pairs)) == len(pairs)
    data = [1 << i for i in range(size)] + [sum(1 << b for b in t) for t in cols]
    original = [1 << i for i in range(r)] + list(matrix)
    for _ in range(4):
        order = rng.sample(range(r+c),r+c)
        expected = greedy(original, [], order)
        actual = greedy(data, early, [real[x] for x in order])
        assert actual == {real[i] for i in expected}


if __name__ == '__main__':
    rng = Random(421)
    count = 0
    for r,c in product(range(4),repeat=2):
        for matrix in product(range(1 << r),repeat=c):
            check(r,matrix,1+count%2,rng)
            count += 1
    print(count, 'matrices,', 4*count, 'greedy checks')
