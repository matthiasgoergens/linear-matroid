"""Decode adaptive threshold queries using only split messages."""
from bisect import bisect_right, insort
from random import Random


def run(n, seed, prices=None, tape=None):
    # Half-open numeric cells [lo,hi). A token at a cut goes right.
    rng = Random(seed)
    read = prices is None
    if read:
        messages = iter(tape)
    tape = []
    bits = queries = inserts = 0
    cells = [(0, 1024, 0, n, [])]
    # Insertion positions and requests depend on previously decoded answers.
    state, answers, all_keys = 0, [], []

    def divide(total, x):
        nonlocal bits
        if read:
            right, small = next(messages)
            x = total-small if right else small
        assert 0 <= x <= total
        small = min(x, total-x)
        tape.append((x > total-x, small))
        bits += 2 * max(1, small.bit_length()) + 2
        return x

    for step in range(4*n):
        if rng.randrange(2):
            key = (state + rng.randrange(1024)) % 1024
            if key in all_keys:
                continue
            inserts += 1
            insort(all_keys, key)
            for a, b, _, _, keys in cells:
                if a <= key < b:
                    insort(keys, key)
                    break
            else:
                raise AssertionError
        else:
            queries += 1
            i = (state + rng.randrange(n)) % n
            idx = next(k for k, cell in enumerate(cells) if cell[2] <= i < cell[3])
            a, b, u, v, keys = cells[idx]
            r = divide(len(keys), None if read else bisect_right(keys, prices[i]))
            lo = keys[r-1] if r else a
            hi = keys[r] if r < len(keys) else b
            pred = lo if r else max((x for x in all_keys if x < a), default=-1)
            succ = hi if r < len(keys) else min((x for x in all_keys if x >= b), default=1024)
            if not read:
                t = bisect_right(all_keys, prices[i])
                assert (pred, succ) == (([-1]+all_keys)[t], (all_keys+[1024])[t])
            answers.append((pred, succ))
            state = (pred*175 + succ*13) % 1024
            # The boundary threshold lo belongs to the middle cell.
            l = max(r-1, 0)
            p = u + divide(v-u, None if read else sum(x < lo for x in prices[u:v]))
            q = p + divide(v-p, None if read else sum(x < hi for x in prices[p:v]))
            assert p <= i < q
            cells[idx:idx+1] = [z for z in ((a,lo,u,p,keys[:l]),
                                              (lo,hi,p,q,keys[l:r]),
                                              (hi,b,q,v,keys[r:])) if z[0]<z[1]]
    assert bits <= 2*(n+inserts) + 18*queries
    if read:
        assert next(messages, None) is None
    return answers, tape, bits


if __name__ == '__main__':
    rng = Random(559)
    count = 0
    for seed in range(2000):
        n = rng.randrange(1, 45)
        prices = sorted(rng.choices([0,1,2,511,1023], k=n) if seed % 2 else
                        rng.choices(range(1024), k=n))
        result = run(n, seed, prices=prices)
        assert result == run(n, seed, tape=result[1])
        count += len(result[0])
    print('2000 adaptive transcripts,', count, 'queries')
