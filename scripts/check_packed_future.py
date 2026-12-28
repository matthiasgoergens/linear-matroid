"""Check fixed ordered slices against all interleavings on small binary examples."""
from itertools import combinations, permutations
from check_boundary import greedy


def partitions(n):
    if n == 0:
        yield ()
        return
    x = n - 1
    for p in partitions(x):
        yield p + ((x,),)
        for i in range(len(p)):
            yield p[:i] + (p[i] + (x,),) + p[i+1:]


def check(cols):
    n = len(cols)
    E = range(n)
    rank = [len(greedy(cols, (), (i for i in E if s >> i & 1))) for s in range(1 << n)]
    ans = {p:greedy(cols, (), p) for p in permutations(E)}
    tests = 0
    for blocks in partitions(n):
        sums = [0]
        for A in blocks:
            mask = sum(1 << i for i in A)
            sums += [s | mask for s in sums]
        k = len(blocks)
        scores = [rank[s] + rank[~s % (1 << n)] - rank[-1] for s in sums]
        bound = min(v for s,v in enumerate(scores)
                    if all(scores[s ^ (1 << i)] <= v for i in range(k)))
        for p,g in ans.items():
            # Concatenation is exactly restriction after contracting earlier blocks.
            q = tuple(i for a in blocks for i in p if i in a)
            assert len(g - ans[q]) <= 2*bound
            tests += 1
    return tests


def sharp(k):
    # One parallel pair for every edge, one endpoint at each block.
    blocks = [[] for _ in range(k)]
    cols = []
    for i,(u,v) in enumerate(combinations(range(k),2)):
        for x in (u,v):
            blocks[x].append(len(cols))
            cols.append(1 << i)
    def answer(p):
        return greedy(cols, (), (x for b in p for x in b))
    loss = len(answer(blocks) - answer(reversed(blocks)))
    assert loss == k*(k-1)//2
    return loss, k*k//4


if __name__ == '__main__':
    total = sum(check([1,2]+[(m >> i) & 3 for i in (0,2,4)]) for m in range(64))
    print(total, 'presentations/partitions/orders checked')
    print('loss, K for 64 blocks:', sharp(64))
