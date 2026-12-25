"""Adversarial brute-force check of HALVING_STALL.md.  Run: uv run python explore_stall_check.py

Part 0: model sanity (candidates of U(r,n) under a partial order = ideals of size r;
        matroid acyclicity criterion vs permutation enumeration).
Part 1: first construction (U(m^2, 2m^2), m = 2^d - 1) for small d, exhaustive where possible.
Part 2: exact closed-form numbers for the first construction up to d = 8/9.
Part 3: second construction (truncated partition matroid) for n = 6, 8, 10, 12.
"""
import itertools
import math
import random
import sys
from fractions import Fraction

import numpy as np

random.seed(12345)


def out(*a):
    print(*a)
    sys.stdout.flush()


# ---------------------------------------------------------------- Part 0
def part0():
    out("=== Part 0: model sanity ===")
    for n in (6, 8):
        r = n // 2
        bad = 0
        trials = 30 if n == 6 else 12
        for _ in range(trials):
            # random poset: random DAG edges along a hidden order
            hidden = list(range(n))
            random.shuffle(hidden)
            edges = [(hidden[i], hidden[j]) for i in range(n) for j in range(i + 1, n) if random.random() < 0.25]
            got = set()
            for p in itertools.permutations(range(n)):
                pos = [0] * n
                for i, x in enumerate(p):
                    pos[x] = i
                if all(pos[a] < pos[b] for a, b in edges):
                    got.add(frozenset(p[:r]))
            ideals = set()
            for c in itertools.combinations(range(n), r):
                s = set(c)
                if all((b not in s) or (a in s) for a, b in edges):
                    ideals.add(frozenset(c))
            if got != ideals:
                bad += 1
        out(f"U({r},{n}): random posets tried={trials}, mismatches (bottom-r sets of linear extensions vs size-r ideals)={bad}")


# ---------------------------------------------------------------- Part 1
class Construction:
    def __init__(self, d, order="blockwise"):
        self.d = d
        m = self.m = 2 ** d - 1
        self.n = 2 * m * m
        # label ids: H block u (1..m), idx j (0 leader): (u-1)*m + j ; L: m*m + (v-1)*m + j
        self.gens = []
        for u in range(1, m + 1):
            for j in range(1, m):
                self.gens.append((self.h(u, j), self.h(u, 0)))
                self.gens.append((self.l(u, 0), self.l(u, j)))
        self.cross = 0
        for u in range(1, m + 1):
            for v in range(1, m + 1):
                if bin(u & v).count("1") % 2 == 1:
                    self.gens.append((self.h(u, 0), self.l(v, 0)))
                    self.cross += 1
        self.orth = [0] * (m + 1)  # bitmask over v (bit v) with u.v = 0, v nonzero
        for u in range(1, m + 1):
            for v in range(1, m + 1):
                if bin(u & v).count("1") % 2 == 0:
                    self.orth[u] |= 1 << v
        self.pos = self.make_order(order)
        for a, b in self.gens:
            assert self.pos[a] < self.pos[b]

    def h(self, u, j):
        return (u - 1) * self.m + j

    def l(self, v, j):
        return self.m * self.m + (v - 1) * self.m + j

    def info(self, x):
        m = self.m
        half = "H" if x < m * m else "L"
        y = x if half == "H" else x - m * m
        return half, y // m + 1, y % m

    def make_order(self, kind):
        m = self.m
        seq = []
        if kind == "blockwise":
            for u in range(1, m + 1):
                seq += [self.h(u, j) for j in range(1, m)] + [self.h(u, 0)]
            for v in range(1, m + 1):
                seq += [self.l(v, j) for j in range(m)]
        elif kind == "layered":
            seq += [self.h(u, j) for u in range(1, m + 1) for j in range(1, m)]
            seq += [self.h(u, 0) for u in range(1, m + 1)]
            seq += [self.l(v, 0) for v in range(1, m + 1)]
            seq += [self.l(v, j) for v in range(1, m + 1) for j in range(1, m)]
        else:  # random legal order
            hs = list(range(m * m))
            random.shuffle(hs)
            p = {x: i for i, x in enumerate(hs)}
            for u in range(1, m + 1):
                blk = [self.h(u, j) for j in range(m)]
                top = max(blk, key=lambda x: p[x])
                lead = self.h(u, 0)
                i, j = hs.index(top), hs.index(lead)
                hs[i], hs[j] = hs[j], hs[i]
                p = {x: i for i, x in enumerate(hs)}
            ls = list(range(m * m, 2 * m * m))
            random.shuffle(ls)
            p = {x: i for i, x in enumerate(ls)}
            for v in range(1, m + 1):
                blk = [self.l(v, j) for j in range(m)]
                bot = min(blk, key=lambda x: p[x])
                lead = self.l(v, 0)
                i, j = ls.index(bot), ls.index(lead)
                ls[i], ls[j] = ls[j], ls[i]
                p = {x: i for i, x in enumerate(ls)}
            seq = hs + ls
        pos = [0] * self.n
        for i, x in enumerate(seq):
            pos[x] = i
        return pos

    # closure-size based settle test (exact for uniform matroids)
    def settled_labels(self, extra):
        n, r = self.n, self.m * self.m
        up = [[] for _ in range(n)]
        dn = [[] for _ in range(n)]
        for a, b in self.gens + list(extra):
            up[a].append(b)
            dn[b].append(a)

        def closure(adj, z):
            seen = {z}
            st = [z]
            while st:
                q = st.pop()
                for w in adj[q]:
                    if w not in seen:
                        seen.add(w)
                        st.append(w)
            return len(seen)

        res = []
        worst_up = worst_dn = 0
        for z in range(n):
            cu = closure(up, z)
            cd = closure(dn, z)
            worst_up = max(worst_up, cu)
            worst_dn = max(worst_dn, cd)
            if cu > n - r:
                res.append((z, "forced in"))
            if cd > r:
                res.append((z, "forced out"))
        return res, worst_up, worst_dn

    # ---------- DP counting of ideals of size m^2 with membership constraints
    def prep_dp(self):
        m = self.m
        deg = m * m
        f = [0] * (deg + 1)
        for j in range(1, m + 1):
            f[j] = math.comb(m - 1, j - 1)
        self.f = f
        self.deg = deg
        self.fpow = [[1] + [0] * deg]
        for _ in range(m):
            self.fpow.append(self.pmul(self.fpow[-1], f))
        g = f[:]
        g[0] = 1
        self.gpow = [[1] + [0] * deg]
        for _ in range(m):
            self.gpow.append(self.pmul(self.gpow[-1], g))
        self.fpow_f = [np.array(p, dtype=np.float64) for p in self.fpow]
        self.gpow_f = [np.array(p, dtype=np.float64) for p in self.gpow]
        # perp table over subsets A of H blocks (bitmask bit u-1)
        full = sum(1 << v for v in range(1, m + 1))
        self.perp = [full] * (1 << m)
        for A in range(1, 1 << m):
            low = A & -A
            u = low.bit_length()
            self.perp[A] = self.perp[A ^ low] & self.orth[u]

    def pmul(self, a, b):
        deg = self.deg
        res = [0] * (deg + 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if i + j > deg:
                        break
                    if y:
                        res[i + j] += x * y
        return res

    def exact_stats(self):
        """exact total, sum |A|, s-distribution, via grouping by (|A|, |perp|)."""
        m = self.m
        classes = {}
        for A in range(1 << m):
            key = (bin(A).count("1"), bin(self.perp[A]).count("1"))
            classes[key] = classes.get(key, 0) + 1
        dist = [0] * (self.deg + 1)
        sumA = 0
        sumB = 0
        maxprod = 0
        for (i, l), cnt in classes.items():
            a, b = self.fpow[i], self.gpow[l]
            tot = 0
            for s in range(self.deg + 1):
                t = a[s] * b[s]
                if t:
                    dist[s] += cnt * t
                    tot += t
            sumA += cnt * i * tot
            # expected |B| : l * f*g^(l-1) weight
            if l > 0:
                c = self.pmul(self.f, self.gpow[l - 1])
                sumB += cnt * l * sum(a[s] * c[s] for s in range(self.deg + 1))
            if i and l:
                maxprod = max(maxprod, i * l)
        return sum(dist), sumA, sumB, dist, maxprod

    def block_poly(self, half, blk, must_in, must_out):
        """returns (zero_allowed, poly for >=1 changes) as float arrays for a special block."""
        m = self.m
        lab = (lambda j: self.h(blk, j)) if half == "H" else (lambda j: self.l(blk, j))
        # 'changed' = dropped for H (label not in I), added for L (label in I)
        f_changed = set()
        f_same = set()
        for j in range(m):
            x = lab(j)
            if half == "H":
                if x in must_out:
                    f_changed.add(j)
                if x in must_in:
                    f_same.add(j)
            else:
                if x in must_in:
                    f_changed.add(j)
                if x in must_out:
                    f_same.add(j)
        zero_ok = 1.0 if not f_changed else 0.0
        poly = np.zeros(m + 1)
        if 0 not in f_same:
            forced = len(f_changed - {0})
            free = (m - 1) - forced - len(f_same - {0})
            for c in range(free + 1):
                poly[1 + forced + c] = math.comb(free, c)
        return zero_ok, poly

    def count(self, must_in=(), must_out=()):
        """float count of size-m^2 ideals containing must_in and avoiding must_out."""
        m, deg = self.m, self.deg
        must_in, must_out = set(must_in), set(must_out)
        spH, spL = {}, {}
        for x in must_in | must_out:
            half, blk, _ = self.info(x)
            (spH if half == "H" else spL)[blk] = None
        for u in spH:
            spH[u] = self.block_poly("H", u, must_in, must_out)
        for v in spL:
            spL[v] = self.block_poly("L", v, must_in, must_out)
        total = 0.0
        spHmask = sum(1 << (u - 1) for u in spH)
        for A in range(1 << m):
            P = self.perp[A]
            i = bin(A & ~spHmask).count("1")
            ph = self.fpow_f[i]
            ok = True
            for u, (z, poly) in spH.items():
                if A >> (u - 1) & 1:
                    ph = np.convolve(ph, poly)[: deg + 1]
                elif z == 0.0:
                    ok = False
                    break
            if not ok:
                continue
            l = bin(P).count("1")
            pl = None
            for v, (z, poly) in spL.items():
                if P >> v & 1:
                    l -= 1
                    q = poly.copy()
                    q[0] = z
                    pl = q if pl is None else np.convolve(pl, q)[: deg + 1]
                elif z == 0.0:
                    ok = False
                    break
            if not ok:
                continue
            base = self.gpow_f[l]
            if pl is not None:
                base = np.convolve(base, pl)[: deg + 1]
            total += float(np.dot(ph, base))
        return total


def direct_d2():
    out("--- d=2 (m=3, n=18): direct enumeration of all C(18,9) subsets ---")
    for order in ("blockwise", "layered", "random"):
        C = Construction(2, order)
        m, n, r = C.m, C.n, 9
        out(f"order={order}: comparisons in history={len(C.gens)}, formula 2m(m-1)+m*2^(d-1)={2*m*(m-1)+m*2**(C.d-1)}")
        pred = [0] * n
        for a, b in C.gens:
            pred[b] |= 1 << a
        ideals = []
        for c in itertools.combinations(range(n), r):
            mask = 0
            for x in c:
                mask |= 1 << x
            if all((pred[x] & ~mask) == 0 for x in c):
                ideals.append(mask)
        tot = len(ideals)
        # orthogonality of supports
        viol = 0
        for I in ideals:
            A = {C.info(x)[1] for x in range(m * m) if not I >> x & 1}
            B = {C.info(x)[1] for x in range(m * m, n) if I >> x & 1}
            if any(bin(u & v).count("1") % 2 for u in A for v in B):
                viol += 1
        out(f"  ideals of size 9: {tot}; ideals whose drop/add supports are not orthogonal: {viol}")
        if order == "blockwise":
            C.prep_dp()
            ex_tot, sumA, sumB, dist, _ = C.exact_stats()
            out(f"  DP exact total={ex_tot} (must equal {tot}); DP float count()={C.count():.1f}")
            touched = sum(1 for I in ideals if not I >> C.h(1, 0) & 1)
            out(f"  P(H block 1 touched): enumeration={touched}/{tot}, DP E|A|/m={Fraction(sumA, ex_tot * m)}, float={C.count(must_out=[C.h(1,0)])/tot:.6f}")
        worst = 0.0
        worst_q = None
        settle_cnt = 0
        settle_closure_mismatch = 0
        nq = 0
        for x in range(n):
            for y in range(n):
                if C.pos[x] < C.pos[y]:
                    nq += 1
                    surv = [I for I in ideals if not ((I >> y & 1) and not (I >> x & 1))]
                    frac = 1 - len(surv) / tot
                    if frac > worst:
                        worst, worst_q = frac, (C.info(x), C.info(y))
                    AND = OR = None
                    a = (1 << n) - 1
                    o = 0
                    for I in surv:
                        a &= I
                        o |= I
                    settled = [z for z in range(n) if (a >> z & 1) or not (o >> z & 1)]
                    s2, _, _ = C.settled_labels([(x, y)])
                    if sorted(z for z, _ in s2) != settled:
                        settle_closure_mismatch += 1
                    if settled:
                        settle_cnt += 1
        out(f"  next comparisons tried (all pairs, adversary answer)={nq}; max fraction refuted={worst:.4f} at {worst_q}; comparisons that settle some label={settle_cnt}; closure-test mismatches={settle_closure_mismatch}")


def dp_small(d, sample=None):
    C = Construction(d, "blockwise")
    m, n = C.m, C.n
    out(f"--- d={d} (m={m}, n={n}): DP over block supports ---")
    out(f"history comparisons={len(C.gens)} formula={2*m*(m-1)+m*2**(d-1)} (= {len(C.gens)/n:.3f} n)")
    C.prep_dp()
    tot, sumA, sumB, dist, maxprod = C.exact_stats()
    out(f"exact number of candidates (size-m^2 ideals)={tot}")
    out(f"max |A|*|B| over nonempty orthogonal supports={maxprod} (claimed <= 2^d={2**d})")
    out(f"P(given H block touched)=E|A|/m={float(Fraction(sumA, tot*m)):.6f}; P(given L block touched)=E|B|/m={float(Fraction(sumB, tot*m)):.6f}; m^(-1/4)={m**-0.25:.4f}")
    thr = math.floor(m ** 1.25)
    out(f"P(s <= floor(m^1.25)={thr})={float(Fraction(sum(dist[:thr+1]), tot)):.6g}; max s with candidates={max(s for s in range(len(dist)) if dist[s])} (claimed <= m*sqrt(m+1)={m*math.sqrt(m+1):.1f})")
    lb = 2 ** ((m - 1) * (2 ** (d // 2) - 1))
    out(f"claimed lower bound 2^((m-1)(2^floor(d/2)-1)) <= total: {lb <= tot} (log2 total={math.log2(tot):.1f}, log2 bound={(m-1)*(2**(d//2)-1)})")
    ftot = float(tot)
    pairs = [(x, y) for x in range(n) for y in range(n) if C.pos[x] < C.pos[y]]
    exhaustive = sample is None
    if not exhaustive:
        pairs = random.sample(pairs, sample)
        # add structured ones
        pairs += [(C.h(1, 1), C.h(1, 2)), (C.h(1, 1), C.h(2, 1)), (C.h(1, 0), C.h(2, 0)), (C.h(1, 1), C.h(2, 0)),
                  (C.h(1, 0), C.l(2, 0)), (C.h(1, 0), C.l(1, 1)), (C.h(1, 1), C.l(2, 1)), (C.l(1, 0), C.l(2, 0)),
                  (C.l(1, 1), C.l(1, 2)), (C.l(1, 1), C.l(2, 1)), (C.l(1, 1), C.l(2, 0))]
    worst = 0.0
    wq = None
    for x, y in pairs:
        frac = C.count(must_in=[y], must_out=[x]) / ftot
        if frac > worst:
            worst, wq = frac, (C.info(x), C.info(y))
    out(f"next comparisons tried={len(pairs)} ({'all' if exhaustive else 'random sample + structured'}); max fraction refuted by adversary answer={worst:.6f} at {wq}")
    if exhaustive:
        cnt = 0
        for x, y in pairs:
            s, _, _ = C.settled_labels([(x, y)])
            if s:
                cnt += 1
        out(f"single comparisons (all) after which some label is settled: {cnt}")
    return C


def multi_query(d, trials):
    C = Construction(d, "blockwise")
    m, n = C.m, C.n
    t = d // 2
    out(f"--- d={d} (n={n}): no-settle test after t=floor(d/2)={t} queries (closure sizes; a label is settled iff |up|>m^2 or |down|>m^2) ---")
    pairs_pool = None
    worst_up = worst_dn = 0
    settled_runs = 0
    for _ in range(trials):
        extra = []
        for _ in range(t):
            x, y = random.sample(range(n), 2)
            if C.pos[x] > C.pos[y]:
                x, y = y, x
            extra.append((x, y))
        s, wu, wd = C.settled_labels(extra)
        worst_up, worst_dn = max(worst_up, wu), max(worst_dn, wd)
        settled_runs += bool(s)
    out(f"random sequences={trials}: runs with a settled label={settled_runs}; max |up-closure|={worst_up}, max |down-closure|={worst_dn}, threshold m^2={m*m}")
    # structured chains through independent blocks
    basis = [1 << i for i in range(t + 1)]
    chainH = [(C.h(basis[i], 0), C.h(basis[i + 1], 1)) for i in range(t)]
    chainL = [(C.l(basis[i], 1), C.l(basis[i + 1], 0)) for i in range(t)]
    for name, ch in (("H chain leader->nonleader of next independent block", chainH), ("L chain nonleader->leader of next independent block", chainL)):
        ok = all(C.pos[a] < C.pos[b] for a, b in ch)
        if not ok:
            ch = [(a, b) if C.pos[a] < C.pos[b] else (b, a) for a, b in ch]
        s, wu, wd = C.settled_labels(ch)
        out(f"structured {name}: settled labels={len(s)}, max |up|={wu}, max |down|={wd}, threshold={m*m}")


# ---------------------------------------------------------------- Part 2
def gauss(n, k):
    if k < 0 or k > n:
        return 0
    num = den = 1
    for i in range(k):
        num *= 2 ** (n - i) - 1
        den *= 2 ** (i + 1) - 1
    return num // den


def closed_form(d, with_small_s=False):
    m = 2 ** d - 1
    total = 0
    sumA = 0
    small = 0
    thr = math.floor(m ** 1.25)
    for a in range(d + 1):
        ga = gauss(d, a)
        L = 2 ** (d - a) - 1
        for i in range(0, 2 ** a):
            Na = sum((-1) ** (a - j) * 2 ** math.comb(a - j, 2) * gauss(a, j) * math.comb(2 ** j - 1, i) for j in range(a + 1))
            if Na == 0:
                continue
            for l in range(L + 1):
                if (i == 0) != (l == 0):
                    continue
                w = math.comb((i + l) * (m - 1), l * m - i) if i else 1
                c = ga * Na * math.comb(L, l)
                total += c * w
                sumA += c * w * i
                if with_small_s:
                    if i == 0:
                        small += c
                    else:
                        for s in range(max(i, l), min(thr, i * m, l * m) + 1):
                            small += c * math.comb(i * (m - 1), s - i) * math.comb(l * (m - 1), s - l)
    return m, total, sumA, small, thr


def part2(dmax):
    out("=== Part 2: exact closed form (Moebius over subspaces), first construction ===")
    out("d  m  n  log2(#candidates)  log2(claimed lower bound)  P(block touched)  m^(-1/4)  ratio  union bound 2t*P (t=floor(d/2))  P(s<=m^1.25)")
    for d in range(2, dmax + 1):
        m, total, sumA, small, thr = closed_form(d, with_small_s=(d <= 8))
        p = Fraction(sumA, total * m)
        pf = float(p)
        lb = (m - 1) * (2 ** (d // 2) - 1)
        l2 = total.bit_length() - 1
        ps = float(Fraction(small, total)) if d <= 8 else float("nan")
        out(f"{d}  {m}  {2*m*m}  {l2}  {lb}  {pf:.6f}  {m**-0.25:.4f}  {pf/m**-0.25:.3f}  {2*(d//2)*pf:.4f}  {ps:.3g}")


# ---------------------------------------------------------------- Part 3
def part3_setup(m, k):
    n = 2 * m
    Lmask = ((1 << m) - 1) << m

    def indep(mask):
        return bin(mask).count("1") <= m and bin(mask & Lmask).count("1") <= k

    bases = [sum(1 << x for x in c) for c in itertools.combinations(range(n), m)
             if bin(sum(1 << x for x in c) & Lmask).count("1") <= k]
    # predecessor masks from fundamental circuits: for y not in B, all x in C(B,y)-y must precede y
    preds = {}
    for B in bases:
        pm = [0] * n
        for y in range(n):
            if not B >> y & 1:
                for x in range(n):
                    if B >> x & 1 and indep((B ^ (1 << x)) | (1 << y)):
                        pm[y] |= 1 << x
        preds[B] = pm
    return n, Lmask, bases, preds


def achievable(n, pm, queries):
    pm = pm[:]
    for x, y in queries:
        pm[y] |= 1 << x
    done = 0
    full = (1 << n) - 1
    while done != full:
        progress = False
        for z in range(n):
            if not done >> z & 1 and (pm[z] & ~done) == 0:
                done |= 1 << z
                progress = True
        if not progress:
            return False
    return True


def perm_table(m, k):
    n = 2 * m
    perms = np.array(list(itertools.permutations(range(n))), dtype=np.int8)
    isL = perms >= m
    cumL_before = np.cumsum(isL, axis=1) - isL
    cumH_before = np.cumsum(~isL, axis=1) - (~isL)
    taken_before = cumH_before + np.minimum(k, cumL_before)
    elig = (~isL) | (cumL_before < k)
    taken = elig & (taken_before < m)
    ids = (taken * (1 << perms.astype(np.int64))).sum(axis=1)
    pos = np.empty_like(perms)
    rows = np.arange(perms.shape[0])
    for i in range(n):
        pos[rows, perms[:, i]] = i
    return pos, ids


def part3():
    out("=== Part 3: second construction (truncated partition matroid, H cheaper than L adversary) ===")
    for m in (3, 4, 5, 6):
        n = 2 * m
        for k in range(1, min(m - 1, 3) + 1):
            n, Lmask, bases, preds = part3_setup(m, k)
            nb = len(bases)
            expect = sum(math.comb(m, s) ** 2 for s in range(k + 1))
            use_perm = n <= 10
            if use_perm:
                pos, ids = perm_table(m, k)
                init = set(np.unique(ids).tolist())
                init_ok = init == set(bases)
            allq = [(x, y) for x in range(n) for y in range(x + 1, n)]  # adversary: identity order, H = 0..m-1 first
            for t in (1, 2, 3):
                if t > k:
                    continue
                if t == 3 and n > 10:
                    seqs = [tuple(random.sample(allq, 3)) for _ in range(3000)]
                    tag = "3000 random"
                else:
                    seqs = list(itertools.combinations(allq, t))
                    tag = "all"
                if use_perm and len(seqs) > 1500:
                    perm_seqs = set(random.sample(range(len(seqs)), 300))
                else:
                    perm_seqs = set(range(len(seqs))) if use_perm else set()
                min_surv = nb
                settle_seqs = 0
                crit_mismatch = 0
                claim_fail = 0
                strong_fail = 0
                min_avoid_frac = 1.0
                for si, seq in enumerate(seqs):
                    surv = [B for B in bases if achievable(n, preds[B], seq)]
                    if si in perm_seqs:
                        mask = np.ones(pos.shape[0], dtype=bool)
                        for x, y in seq:
                            mask &= pos[:, x] < pos[:, y]
                        if set(np.unique(ids[mask]).tolist()) != set(surv):
                            crit_mismatch += 1
                    min_surv = min(min_surv, len(surv))
                    a = (1 << n) - 1
                    o = 0
                    for B in surv:
                        a &= B
                        o |= B
                    if a or (o != (1 << n) - 1):
                        settle_seqs += 1
                    touched = 0
                    for x, y in seq:
                        touched |= (1 << x) | (1 << y)
                    Hmask = (1 << m) - 1
                    ss = set(surv)
                    avoid = 0
                    for B in bases:
                        changed = B ^ Hmask
                        if changed & touched == 0:
                            avoid += 1
                            if B not in ss:
                                strong_fail += 1
                                if bin(B & Lmask).count("1") == k:
                                    claim_fail += 1
                    min_avoid_frac = min(min_avoid_frac, avoid / nb)
                claimed = "claimed regime (t<k)" if t < k else "OUTSIDE claim (t>=k)"
                out(f"n={n} m={m} k={k} t={t} [{claimed}] bases={nb} (formula {expect}{', all achievable initially: ' + str(init_ok) if use_perm else ''}); sequences={len(seqs)} ({tag}); "
                    f"min surviving fraction={min_surv/nb:.4f}; min fraction avoiding queried labels={min_avoid_frac:.4f} (note's bound 1-2tk/m={1-2*t*k/m:.4f}); "
                    f"sequences with a settled label={settle_seqs}; avoiding-bases with exactly k additions that were refuted={claim_fail}; avoiding-bases (any s) refuted={strong_fail}; "
                    f"criterion-vs-permutation mismatches={crit_mismatch} over {len(perm_seqs)} sequences checked by full permutation enumeration")


if __name__ == "__main__":
    which = sys.argv[1:] or ["0", "1", "2", "3"]
    if "0" in which:
        part0()
    if "1" in which:
        out("=== Part 1: first construction, small d ===")
        direct_d2()
        dp_small(3)
        multi_query(3, 200)
        dp_small(4, sample=25)
        multi_query(4, 300)
        multi_query(5, 60)
        multi_query(6, 10)
    if "2" in which:
        part2(9)
    if "3" in which:
        part3()
