"""Inspect both projected graphs in the star example after reference releases."""
from random import Random
from check_boundary import greedy
from check_batch_repair import scan
from check_release_context import subsets


def check(k, trials=0):
    N = k*k
    d = 1 << (2*N)
    b = [1 << i for i in range(N)]
    r = [x << N for x in b]
    z = [x ^ y ^ d for x, y in zip(b, r)]
    cols = z + b + [sum(b[j::k]) for j in range(k)]*k + r + [d]
    E = set(range(len(cols)))
    B = set(range(N, 2*N)) | set(range(3*N, 4*N+1))
    copies = set(range(2*N, 3*N))
    rng = Random(442)
    def instances():
        if trials:
            for _ in range(trials):
                V = {x for x in E if rng.randrange(4)}
                yield V, {x for x in V if rng.randrange(2)}
        else:
            for V in subsets(sorted(E)):
                for A in subsets(sorted(V)):
                    yield V, A
    count = 0
    for V, A in instances():
        def rank(U):
            return len(greedy(cols, B-V, U))

        def dual(U):
            return len(U)+rank(V-U)-len(B & V)

        for rev, mat, basis in [(False,rank,B & V),(True,dual,V-B)]:
            seq = sorted(V, reverse=rev)
            rows = basis-A
            train = scan(mat, rows, [x for x in seq if x not in rows])
            trial = train | rows
            assert not ((V-trial if rev else trial) & copies)
            if rev:
                for x in rows & copies:
                    assert x in scan(mat, trial-{x}, [y for y in seq if y not in trial-{x}])
            edges = []
            for x in V-trial:
                if not rev and x in copies:
                    continue
                for y in rows:
                    if seq.index(x) > seq.index(y) or mat(trial-{y} | {x}) < len(trial):
                        continue
                    assert y not in copies
                    if 4*N in (x,y) or x % N != y % N:
                        edges.append((x,y))
            assert any(all(any(v == 4*N or v % N == i for v in edge)
                           for edge in edges) for i in range(N))
        count += 1
    return count


if __name__ == '__main__':
    print(check(1), 'exhaustive one-cell cases,', check(3, 500), 'random nine-cell cases')
