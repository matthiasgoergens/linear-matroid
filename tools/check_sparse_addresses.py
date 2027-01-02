"""One-sided address recovery on every oriented 3 by 3 bipartite graph."""
from itertools import product


def check(graph):
    out = [[3+y for y in range(3) if graph >> (3*x+y) & 1] for x in range(3)]
    inc = [[x for x in range(3) if 3+y in out[x]] for y in range(3)]
    count = 0
    for b in product(range(3), repeat=6):
        if any(b[x] > b[y] for x in range(3) for y in out[x]):
            continue
        # Skip isolated vertices of the equal-address graph.
        live = {i for x in range(3) for y in out[x] if b[x] == b[y] for i in (x,y)}
        for mask in range(8):
            selected = {3+y for y in range(3) if mask >> y & 1}
            if not selected <= live or any(
                    not any(y in selected and b[x] == b[y] for y in out[x])
                    for x in range(3) if x in live):
                continue
            guess = {y:b[y] for y in selected}
            for x in range(3):
                if x in live:
                    guess[x] = min(guess[y] for y in out[x] if y in selected)
            for y in range(3):
                if 3+y in live:
                    guess[3+y] = max(guess[x] for x in inc[y] if x in live)
            assert guess == {i:b[i] for i in live}
            count += 1
    return count


if __name__ == "__main__":
    print(sum(check(graph) for graph in range(512)), "admissible codes")
