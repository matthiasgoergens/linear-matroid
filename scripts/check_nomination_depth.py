"""Vary one representative with every other swap held fixed."""
from random import Random
from itertools import combinations
from check_collision_wave import instance
from check_nomination_tail import walk


def check(C, D, F):
    def answer(i, j):
        x, = F(D | {i,j}) - F(D | {i})
        return x
    labels = {(i,j): answer(i,j) for i in C for j in C if i != j}
    for i,j in combinations(C, 2):
        assert labels[i,j] == labels[j,i]
    for i,j,k in combinations(C, 3):
        assert len({labels[i,j], labels[j,k], labels[i,k]}) == 2
    for S in (C, sorted(C)[::2]):
        depths = [len({labels[i,j] for j in S if i != j}) for i in S]
        assert sum(2**(len(S)-d) for d in depths) == 2**len(S)


def main():
    rng = Random(14962)
    count = mixed = 0
    for r in range(2, 12):
        for _ in range(100):
            cols = [1 << i for i in range(r)] + [rng.randrange(1, 2**r) for _ in range(r)]
            order = list(range(2*r))
            rng.shuffle(order)
            rows, F, _ = instance(r, cols, order)
            for D, noms, pivots in walk(rows, F, rng.choice):
                for i in pivots:
                    C = {j for j in noms if noms[j] == noms[i]}
                    if len(C) > 1:
                        check(C, D | (pivots - {i}), F)
                        count += 1
                        mixed += len(pivots) > 1
    print(count, 'classes including', mixed, 'with simultaneous swaps')


if __name__ == '__main__':
    main()
