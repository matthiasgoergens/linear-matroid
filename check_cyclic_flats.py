"""Brute-force checks for the pivot / cyclic-flat statements of CYCLIC_FLATS.md.

Model: matroid on m labels given by a rank table over all subsets (m <= 16).
For a cut p of an order, A_p = first p labels and
    s(A) = #coloops(M|A) + #loops(M/A)
is the number of labels one threshold pivot at that cut settles.

Checks, for every order tested:
  (L)  Z = cl(cyc(A)) is a cyclic flat and |A symdiff Z| <= s(A)          (general lemma)
  (A)  sum_p s(A_p) >= LB(M) = min over chains of cyclic flats of sum floor(gap^2/4)
  (P)  s(A_p) = number of labels whose critical partner lies on the other side of the cut
  (R)  mean over all orders of sum_p s(A_p) >= floor(m^2/4)                 (random order)
and reports min over orders of sum_p s(A_p) against LB and UB = min over chains of sum gap^2.

Usage: uv run python thm_a.py
"""
import itertools
import random
import sys


def popcount(x):
    return bin(x).count("1")


class Matroid:
    def __init__(self, m, rank_of_mask, name):
        self.m = m
        self.name = name
        self.full = (1 << m) - 1
        self.r = [rank_of_mask(S) for S in range(1 << m)]
        r = self.r
        self.s = [0] * (1 << m)
        self.cyc = [0] * (1 << m)
        self.cl = [0] * (1 << m)
        for A in range(1 << m):
            col = 0
            loops = 0
            for e in range(m):
                b = 1 << e
                if A & b:
                    if r[A ^ b] == r[A] - 1:
                        col |= b
                else:
                    if r[A | b] == r[A]:
                        loops |= b
            self.s[A] = popcount(col) + popcount(loops)
            self.cyc[A] = A & ~col
            self.cl[A] = A | loops
        self.cyclic_flats = [A for A in range(1 << m) if self.s[A] == 0]

    def chain_bounds(self):
        """min over chains of cyclic flats from the bottom to the top of
        sum floor(g^2/4) (LB) and of sum g^2 (UB)."""
        Z = sorted(self.cyclic_flats, key=popcount)
        if 0 not in Z or self.full not in Z:
            return None, None
        lb = {0: 0}
        ub = {0: 0}
        for i, z in enumerate(Z):
            if z == 0:
                continue
            bl = bu = None
            for y in Z[:i]:
                if y & ~z:
                    continue
                if y == z or y not in lb:
                    continue
                g = popcount(z) - popcount(y)
                cl_ = lb[y] + (g * g) // 4
                cu_ = ub[y] + g * g
                if bl is None or cl_ < bl:
                    bl = cl_
                if bu is None or cu_ < bu:
                    bu = cu_
            lb[z] = bl
            ub[z] = bu
        return lb[self.full], ub[self.full]

    def greedy_partners(self, order):
        """order: list of labels, lightest first.  Returns partner position
        (1-based positions; 0 = loop, m+1 = coloop / no partner)."""
        m, r = self.m, self.r
        pos = {e: i + 1 for i, e in enumerate(order)}
        G = 0
        prefix = 0
        winners = []
        partner = {}
        for e in order:
            b = 1 << e
            if r[prefix | b] > r[prefix]:
                winners.append(e)
                G |= b
            else:
                # heaviest element of the fundamental circuit other than e
                # = last winner w such that e not in cl(winners before w)
                acc = 0
                p = 0
                for w in winners:
                    if r[acc | b] == r[acc]:
                        break
                    acc |= 1 << w
                    p = pos[w]
                # after loop: if e in cl(acc) with acc including w up to p
                partner[e] = p if r[acc | b] == r[acc] else 0
                if r[b] == 0:
                    partner[e] = 0
            prefix |= b
        # winners: lightest loser whose fundamental circuit contains it
        for w in winners:
            partner[w] = m + 1
            for x in order:
                if (G >> x) & 1:
                    continue
                # is w in C(G, x)?  iff x not in cl(G - w)
                Gm = G & ~(1 << w)
                if r[Gm | (1 << x)] > r[Gm]:
                    partner[w] = pos[x]
                    break
        return pos, partner


def check_order(M, order, lb):
    m = M.m
    A = 0
    total = 0
    pos, partner = M.greedy_partners(order)
    for p in range(0, m + 1):
        if p > 0:
            A |= 1 << order[p - 1]
        sA = M.s[A]
        total += sA
        Z = M.cl[M.cyc[A]]
        assert M.s[Z] == 0, (M.name, order, p, "cl(cyc(A)) not a cyclic flat")
        assert popcount(A ^ Z) <= sA, (M.name, order, p, "symdiff bound")
        strad = 0
        for e in order:
            a, b = pos[e], partner[e]
            lo, hi = min(a, b), max(a, b)
            if lo <= p < hi:
                strad += 1
        assert strad == sA, (M.name, order, p, strad, sA, "partner straddle")
    if lb is not None:
        assert total >= lb, (M.name, order, total, lb)
    return total


# ---------- families ----------

def uniform(r, m):
    return Matroid(m, lambda S: min(r, popcount(S)), "U(%d,%d)" % (r, m))


def binary(cols, name):
    m = len(cols)

    def rk(S):
        basis = []
        for e in range(m):
            if (S >> e) & 1:
                v = cols[e]
                for b in basis:
                    v = min(v, v ^ b)
                if v:
                    basis.append(v)
        return len(basis)

    return Matroid(m, rk, name)


def nested(layers, ranks, name=None):
    """layers: sizes d_1..d_k, ranks rho_1<..<rho_k of the cyclic flats."""
    m = sum(layers)
    masks = []
    acc = 0
    off = 0
    for d in layers:
        acc |= ((1 << d) - 1) << off
        off += d
        masks.append(acc)

    def rk(S):
        best = popcount(S)
        for Z, rho in zip(masks, ranks):
            best = min(best, rho + popcount(S & ~Z))
        return best

    return Matroid(m, rk, name or "nested%s%s" % (layers, ranks))


def staircase(r):
    return nested([2] * r, list(range(1, r + 1)), "S_%d" % r)


def poset_staircase(n, less, name):
    """S_P: pairs 0..n-1, labels 2i, 2i+1; less = set of (j, i) with j < i in P
    (transitively closed).  rank(X) = min over ideals J of |J| + |X - Z_J|."""
    ideals = []
    for J in range(1 << n):
        ok = True
        for (j, i) in less:
            if (J >> i) & 1 and not (J >> j) & 1:
                ok = False
                break
        if ok:
            ZJ = 0
            for i in range(n):
                if (J >> i) & 1:
                    ZJ |= 3 << (2 * i)
            ideals.append((popcount(J), ZJ))

    def rk(S):
        return min(k + popcount(S & ~Z) for k, Z in ideals)

    return Matroid(2 * n, rk, name)


def direct_sum_uniform(blocks):
    m = sum(b for _, b in blocks)
    spec = []
    off = 0
    for r, b in blocks:
        spec.append((r, ((1 << b) - 1) << off))
        off += b

    def rk(S):
        return sum(min(r, popcount(S & mask)) for r, mask in spec)

    return Matroid(m, rk, "sum%s" % (blocks,))


def graphic(n, edges, name):
    cols = [(1 << u) ^ (1 << v) for u, v in edges]
    return binary(cols, name)


def families():
    out = []
    out.append(uniform(3, 7))
    out.append(uniform(4, 8))
    out.append(staircase(3))
    out.append(staircase(4))
    out.append(nested([3, 2, 3], [1, 2, 4]))
    out.append(nested([4, 4], [2, 4]))
    out.append(direct_sum_uniform([(1, 2)] * 4))
    out.append(direct_sum_uniform([(2, 4), (2, 4)]))
    out.append(binary([1, 2, 3, 4, 5, 6, 7], "PG(2,2)"))
    out.append(binary([8 | x for x in range(8)], "AG(3,2)"))
    out.append(graphic(4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], "K4"))
    out.append(graphic(4, [(0, 1), (0, 1), (0, 2), (1, 2), (0, 3), (2, 3), (1, 3), (1, 3)], "fan8"))
    # poset staircases on 4 pairs
    out.append(poset_staircase(4, {(0, 2), (1, 2), (0, 3), (1, 3)}, "S_P(2+2 complete)"))
    out.append(poset_staircase(4, {(0, 1), (0, 2), (0, 3), (1, 3), (2, 3)}, "S_P(diamond)"))
    out.append(poset_staircase(4, {(0, 2), (1, 3)}, "S_P(two chains)"))
    rnd = random.Random(7)
    for t in range(4):
        cols = [rnd.randrange(1, 16) for _ in range(8)]
        out.append(binary(cols, "randbin8_%d" % t))
    return out


def main():
    exhaustive_limit = 8
    for M in families():
        lb, ub = M.chain_bounds()
        m = M.m
        loopless = all(M.r[1 << e] == 1 for e in range(m))
        coloopless = all(M.r[M.full ^ (1 << e)] == M.r[M.full] for e in range(m))
        best = None
        best_orders = 0
        acc = 0
        cnt = 0
        if m <= exhaustive_limit:
            it = itertools.permutations(range(m))
        else:
            rnd = random.Random(1)
            it = (rnd.sample(range(m), m) for _ in range(20000))
        for order in it:
            tot = check_order(M, list(order), lb)
            acc += tot
            cnt += 1
            if best is None or tot < best:
                best, best_orders = tot, 1
            elif tot == best:
                best_orders += 1
        mean = acc / cnt
        assert mean >= (m * m) // 4 - 1e-9, (M.name, mean)
        print("%-22s m=%2d rank=%d loopless=%s coloopless=%s #cyclic flats=%3d  LB=%s  min over orders=%d (attained by %d of %d)  UB=%s  mean=%.2f  floor(m^2/4)=%d"
              % (M.name, m, M.r[M.full], loopless, coloopless, len(M.cyclic_flats), lb, best, best_orders, cnt, ub, mean, (m * m) // 4))
        sys.stdout.flush()


if __name__ == "__main__":
    main()
