"""Exact deterministic comparison complexity of minimum-basis selection for
small matroids, by minimax over partial orders."""
import itertools, random, sys
sys.setrecursionlimit(100000)

def rank_table_binary(vecs):
    n = len(vecs); tab = [0] * (1 << n)
    for s in range(1, 1 << n):
        ech = []
        for i in range(n):
            if s >> i & 1:
                v = vecs[i]
                for b in ech: v = min(v, v ^ b)
                if v: ech.append(v); ech.sort(reverse=True)
        tab[s] = len(ech)
    return tab

def rank_table_uniform(r, n):
    return [min(r, bin(s).count("1")) for s in range(1 << n)]

def solve(n, rk):
    # state: tuple of "below" masks, transitively closed
    memo = {}
    def determined(below):
        above = [0] * n
        for e in range(n):
            for x in range(n):
                if below[e] >> x & 1: above[x] |= 1 << e
        for e in range(n):
            lo = below[e]
            can_win = rk[lo | 1 << e] > rk[lo]
            hi = ((1 << n) - 1) & ~above[e] & ~(1 << e)
            can_lose = rk[hi | 1 << e] == rk[hi]
            if can_win and can_lose: return False
        return True
    def add(below, a, b):  # a < b
        nb = list(below)
        down = below[a] | 1 << a
        for x in range(n):
            if x == b or below[x] >> b & 1: nb[x] |= down
        return tuple(nb)
    def D(below, budget):
        if determined(below): return 0
        if budget == 0: return 99
        key = below
        if key in memo and (memo[key][1] or memo[key][0] > budget):
            return memo[key][0] if memo[key][1] else 99
        best = 99
        for a in range(n):
            for b in range(a + 1, n):
                if below[a] >> b & 1 or below[b] >> a & 1: continue
                lim = min(best - 1, budget) - 1
                if lim < 0: break
                d1 = D(add(below, a, b), lim)
                if d1 > lim: continue
                d2 = D(add(below, b, a), lim)
                best = min(best, 1 + max(d1, d2))
        if best <= budget: memo[key] = (best, True)
        else:
            memo[key] = (budget, False); best = 99
        return best
    start = tuple([0] * n)
    for budget in range(0, n * n):
        memo.clear()
        if D(start, budget) <= budget: return budget

if __name__ == "__main__":
    n = int(sys.argv[1])
    for r in range(1, n):
        print("U(%d,%d): %d" % (r, n, solve(n, rank_table_uniform(r, n))), flush=True)
    rng = random.Random(3)
    best = {}
    for _ in range(int(sys.argv[2])):
        r = rng.randrange(2, n)
        vecs = [rng.randrange(1, 1 << r) for _ in range(n)]
        d = solve(n, rank_table_binary(vecs))
        if d > best.get(r, (0,))[0]: best[r] = (d, vecs)
    for r in sorted(best): print("binary rank<=%d: max %d at %s" % (r, best[r][0], best[r][1]))
