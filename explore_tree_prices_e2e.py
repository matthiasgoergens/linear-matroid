"""End-to-end exploration of the TREE_PRICES.md predictor.

Independent implementation (not derived from check_tree_prices.py) of

  * the simultaneous tree lemma: scale paths, input groups, two-directional
    pack summaries with smallest-first merging, the per-path chain with
    forecast records restarted per band, and the proof's bookkeeping
    (straddle discards, boosted misses, links);
  * the reduction "From comparisons to a basis": k laminar quota systems,
    tight quotas as marks, assignment of each outsider to a system, any
    linear extension of the recorded comparisons, greedy basis H.

Every weight comparison goes through a counting oracle.  Structure is free.

How the exponential forecast phase is executed (see report in --help):

  literal   explicit enumeration of every record (cuts, ranks, tree shapes);
            feasible for prefix length M <= 5 or so.
  dp        exact class-level transfer DP.  Records with the same cuts and
            the same current ranks have the same mass and there are
            prod Cat(gap) of them (PRICE_CHAIN.md section 2), so slot masses
            are path counts.  Integer arithmetic, no approximation.
            Cross-checked against 'literal' in the self test.
  sort      when B >= 5M every slot has mass >= 1 > total/F, so every slot
            is marked and no record is ever boosted.  This is exactly what
            the note's algorithm does then; the masses are not computed.
  surrogate NOT the note's algorithm: evenly spaced marks, fewer than F.
            Used only when M exceeds the dp cap and only where explicitly
            enabled; such rows are flagged and no mass claim is asserted.

Usage:  uv run python explore_tree_prices_e2e.py [--quick] [--mutants]
"""
import argparse
import itertools
import math
import random
import sys
import time
from bisect import bisect_right
from functools import lru_cache
from heapq import heapify, heappop, heappush

MUT = set()          # active mutations (names in MUTANTS below)
ONLY_FINAL = False   # keep only the lemma's guarantee and |G-H| <= |Z|


class TooBig(Exception):
    """A band-run whose forecast phase cannot be executed exactly."""


def check(cond, msg):
    if not cond:
        raise AssertionError(msg() if callable(msg) else msg)


def icheck(cond, msg):
    """Internal invariant; switched off to see what the end result catches."""
    if not ONLY_FINAL:
        check(cond, msg)


def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b


def band_of(s):
    return (s.bit_length() - 1) // 2


def cap_of(j, J):
    return 1 if j < J else 2 ** j


# ---------------------------------------------------------------- oracle

class Oracle:
    def __init__(self, rank):
        self.rank = rank
        self.count = 0
        self.known = {}

    def less(self, x, y):
        check(x != y, 'self comparison')
        key = (x, y) if x < y else (y, x)
        r = self.known.get(key)
        if r is None:
            self.count += 1
            r = self.rank[key[0]] < self.rank[key[1]]
            self.known[key] = r
        return r if key[0] == x else not r

    def knows(self, x, y):
        return ((x, y) if x < y else (y, x)) in self.known

    def edges(self):
        for (x, y), r in self.known.items():
            yield (x, y) if r else (y, x)


def closure_below(n, rank, edge_iter):
    """below[v] = bitmask of labels certified cheaper than v by transitivity."""
    preds = [[] for _ in range(n)]
    for lo, hi in edge_iter:
        check(rank[lo] < rank[hi], 'oracle edge against the true order')
        preds[hi].append(lo)
    below = [0] * n
    for v in sorted(range(n), key=rank.__getitem__):
        acc = 0
        for u in preds[v]:
            acc |= below[u] | (1 << u)
        below[v] = acc
    return below


# ------------------------------------------------------------------ tree

class Tree:
    """Laminar family + singletons + whole set; nodes are leaf bitmasks."""

    def __init__(self, n, family):
        full = (1 << n) - 1
        sets = set(family) | {full} | {1 << x for x in range(n)}
        sets.discard(0)
        self.n = n
        self.mask = sorted(sets, key=lambda s: (-s.bit_count(), s))
        N = len(self.mask)
        self.idx = {s: v for v, s in enumerate(self.mask)}
        self.size = [s.bit_count() for s in self.mask]
        self.parent = [-1] * N
        self.children = [[] for _ in range(N)]
        self.leafnode = [-1] * n
        cur = [-1] * n
        for v, s in enumerate(self.mask):
            first = True
            for x in bits(s):
                if first:
                    p = cur[x]
                    first = False
                check(cur[x] == p, 'family is not laminar')
                cur[x] = v
            self.parent[v] = p
            if p >= 0:
                self.children[p].append(v)
            if self.size[v] == 1:
                self.leafnode[s.bit_length() - 1] = v
        self.scale = [s.bit_length() - 1 for s in self.size]
        for v in range(N):
            check(len(self.children[v]) != 1, 'unary node')
        self.tops = sorted(
            (v for v in range(N) if self.size[v] > 1 and
             (self.parent[v] < 0 or self.scale[self.parent[v]] != self.scale[v])),
            key=lambda v: (self.size[v], v))

    def dfs_leaves(self):
        out, stack = [], [0]
        while stack:
            v = stack.pop()
            if self.size[v] == 1:
                out.append(self.mask[v].bit_length() - 1)
            stack.extend(reversed(self.children[v]))
        return out


# ------------------------------------------------- forecast record systems

CAT = [1]
for _i in range(400):
    CAT.append(CAT[-1] * 2 * (2 * _i + 1) // (_i + 2))


@lru_cache(maxsize=None)
def shapes(g):
    """All ordered binary trees with g internal nodes; None is a leaf."""
    if g == 0:
        return (None,)
    out = []
    for left in range(g):
        for a in shapes(left):
            for b in shapes(g - 1 - left):
                out.append((a, b))
    return tuple(out)


@lru_cache(maxsize=None)
def tsize(t):
    return 0 if t is None else 1 + tsize(t[0]) + tsize(t[1])


class LiteralRecords:
    """Every record of the note, one dictionary entry each."""

    def __init__(self, M, m0, F):
        self.M, self.m, self.F = M, m0, F
        self.rec = {}
        for cuts in itertools.combinations_with_replacement(range(M + 1), M):
            for ranks in itertools.combinations(range(1, M + 1), m0):
                ext = (0,) + ranks + (M + 1,)
                gaps = [ext[i + 1] - ext[i] - 1 for i in range(m0 + 1)]
                for sh in itertools.product(*[shapes(g) for g in gaps]):
                    self.rec[(cuts, ranks, sh)] = 1

    def masses(self, ax):
        arr = [0] * (self.m + 1)
        for (cuts, ranks, _), w in self.rec.items():
            arr[bisect_right(ranks, cuts[ax])] += w
        return arr

    def hit(self, i):
        new = {}
        for (cuts, ranks, sh), w in self.rec.items():
            t = sh[i]
            if t is None:
                continue                      # gap had no internal node
            base = ranks[i - 1] if i else 0
            r = base + tsize(t[0]) + 1
            new[(cuts, ranks[:i] + (r,) + ranks[i:],
                 sh[:i] + (t[0], t[1]) + sh[i + 1:])] = w
        self.rec = new
        self.m += 1

    def miss(self, ax, lo, hi):
        if 'no_boost' in MUT:
            return
        for key in self.rec:
            h = bisect_right(key[1], key[0][ax])
            if lo < h < hi:
                self.rec[key] *= self.F

    def total(self):
        return sum(self.rec.values())


class DPRecords:
    """Exact class-level masses.

    A class is (cuts, current ranks).  Its mass is
        prod_gaps Cat(gap) * prod_{missed a} F^[L_a <= l(c_a) <= U_a]
    where l(c) counts current ranks <= c and [L_a, U_a] is the boosted open
    slot interval of miss a transported to current slot coordinates.
    Slots are swept left to right; within slot l a lattice walk interleaves
    'next key (attachment order) takes its cut here' with 'one more unused
    rank in this gap'.
    """

    def __init__(self, M, m0, F, carried=()):
        self.M, self.m, self.F = M, m0, F
        self.missed = {a: (L, U) for a, L, U in carried}

    def hit(self, i):
        self.m += 1
        for a, (L, U) in list(self.missed.items()):
            self.missed[a] = (L if L <= i else L + 1, U + 1 if U >= i else U)

    def miss(self, ax, lo, hi):
        if 'no_boost' in MUT:
            return
        self.missed[ax] = (lo + 1, hi - 1)

    def masses(self, ax):
        M, m, F = self.M, self.m, self.F
        D = M - m
        ms = self.missed

        def w(a, l):
            t = ms.get(a)
            return F if t is not None and t[0] <= l <= t[1] else 1

        # backward: bk[l][G][g] for the state "key ax just consumed in slot l"
        nxt = None                       # bstart_{l+1}[a][G], a in ax+1..M
        bk_keep = [None] * (m + 1)
        for l in range(m, -1, -1):
            tab = {}
            for a in range(M, ax, -1):
                wa = w(a, l) if a < M else 0
                up = tab.get(a + 1)
                rows = [None] * (D + 1)
                for G in range(D, -1, -1):
                    row = [0] * (G + 1)
                    for g in range(G, -1, -1):
                        v = 0
                        if a < M:
                            v = up[G][g] * wa
                        if G < D:
                            v += rows[G + 1][g + 1]
                        if l < m:
                            v += CAT[g] * nxt[a][G]
                        elif a == M and G == D:
                            v += CAT[g]
                        row[g] = v
                    rows[G] = row
                tab[a] = rows
            bk_keep[l] = tab[ax + 1]
            nxt = {a: [tab[a][G][0] for G in range(D + 1)] for a in tab}
        # forward
        start = [[0] * (D + 1) for _ in range(ax + 1)]
        start[0][0] = 1
        out = [0] * (m + 1)
        for l in range(m + 1):
            cur = []
            for a in range(ax + 1):
                wa = w(a - 1, l) if a else 0
                rows = []
                for G in range(D + 1):
                    row = [0] * (G + 1)
                    for g in range(G + 1):
                        v = start[a][G] if g == 0 else rows[G - 1][g - 1]
                        if a:
                            v += cur[a - 1][G][g] * wa
                        row[g] = v
                    rows.append(row)
                cur.append(rows)
            wx = w(ax, l)
            bk = bk_keep[l]
            tot = 0
            fr = cur[ax]
            for G in range(D + 1):
                fg, bg = fr[G], bk[G]
                for g in range(G + 1):
                    if fg[g]:
                        tot += fg[g] * bg[g]
            out[l] = tot * wx
            if l < m:
                start = [[sum(cur[a][G][g] * CAT[g] for g in range(G + 1))
                          for G in range(D + 1)] for a in range(ax + 1)]
        return out

    def total(self):
        return sum(self.masses(0)) if self.M else 1


class BothRecords:
    """Literal and DP side by side; every mass vector must agree."""

    def __init__(self, M, m0, F):
        self.a, self.b = LiteralRecords(M, m0, F), DPRecords(M, m0, F)

    def masses(self, ax):
        x, y = self.a.masses(ax), self.b.masses(ax)
        check(x == y, lambda: f'literal/dp mass mismatch {x} {y}')
        return x

    def hit(self, i):
        self.a.hit(i)
        self.b.hit(i)

    def miss(self, ax, lo, hi):
        self.a.miss(ax, lo, hi)
        self.b.miss(ax, lo, hi)

    def total(self):
        x, y = self.a.total(), self.b.total()
        check(x == y, 'literal/dp total mismatch')
        return x


def spill_marks(mass, total, F):
    """Scan slots; mark and reset when accumulated mass exceeds total/F."""
    marks, acc = [], 0
    for h, w in enumerate(mass):
        if 'heavy_only' in MUT:
            acc = w
        else:
            acc += w
        if acc * F > total:
            marks.append(h)
            acc = 0
    return marks


def slot_search(x, chain, marks, oracle):
    """Binary search for the true slot among marked slots.

    Member t (one-based) is chain[t-1].  Slot t is a hit iff
    member t < x < member t+1.  Returns (True, t) or (False, lo, hi) with
    lo < true slot < hi consecutive marks (sentinels -1 and len(chain)+1).
    """
    m = len(chain)
    lo, hi = -1, len(marks)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        t = marks[mid]
        if t >= 1 and oracle.less(x, chain[t - 1]):
            hi = mid
        elif 'no_neighbour' in MUT:
            return (True, t)
        elif t < m and oracle.less(chain[t], x):
            lo = mid
        else:
            return (True, t)
    return (False, marks[lo] if lo >= 0 else -1,
            marks[hi] if hi < len(marks) else m + 1)


# --------------------------------------------------------- the algorithm

class Opts:
    def __init__(self, forecast='dp', dp_cap=28, lit_cap=5, surrogate=False,
                 shortcut=True):
        self.forecast = forecast      # 'dp' | 'literal' | 'both'
        self.dp_cap = dp_cap
        self.lit_cap = lit_cap
        self.surrogate = surrogate
        self.shortcut = shortcut


def merge_dir(A, B, q, upper, oracle):
    """Merge two rep-sorted pack lists and greedily concatenate up to q."""
    merged, i, j = [], 0, 0
    while i < len(A) and j < len(B):
        if oracle.less(A[i][0], B[j][0]):
            merged.append(A[i])
            i += 1
        else:
            merged.append(B[j])
            j += 1
    merged.extend(A[i:])
    merged.extend(B[j:])
    out, cur, cs = [], [], 0

    def flush():
        reps = tuple(p[0] for p in cur)
        last = upper != ('round_dir' in MUT)
        members = tuple(x for p in cur for x in p[1])
        out.append((reps[-1] if last else reps[0], members, reps))

    for p in merged:
        if cur and cs + len(p[1]) > q:
            flush()
            cur, cs = [], 0
        cur.append(p)
        cs += len(p[1])
    if cur:
        flush()
    return out


def run_tree(tree, oracle, J, K, opts):
    """The comparison procedure of the lemma.  Uses no hidden information."""
    n = tree.n
    T = dict(paths=[], J=J, K=K, modes={}, inputs={}, work={}, nmerge={},
             keys={}, sumM={}, merge_comps=0, chain_comps=0, maxM=0)
    summary = {}
    for x in range(n):
        summary[tree.leafnode[x]] = ([(x, (x,))], [(x, (x,))])

    def bump(d, j, v):
        d[j] = d.get(j, 0) + v

    for top in tree.tops:
        nodes, u = [], top
        while True:
            nodes.append(u)
            same = [c for c in tree.children[u]
                    if tree.size[c] > 1 and tree.scale[c] == tree.scale[u]]
            icheck(len(same) <= 1, 'two children of the parent scale')
            if not same:
                break
            u = same[0]
        nodes.reverse()                                   # bottom to top
        onpath = set(nodes)
        groups = []
        for pos, u in enumerate(nodes):
            for c in tree.children[u]:
                if c in onpath:
                    continue
                up, lo = summary[c]
                keys = list(dict.fromkeys([p[0] for p in up] + [p[0] for p in lo]))
                g = dict(node=c, pos=pos, attach=u, size=tree.size[c],
                         band=band_of(tree.size[c]), up=up, lo=lo, keys=keys)
                groups.append(g)
                bump(T['inputs'], g['band'], g['size'])
                bump(T['keys'], g['band'], len(keys))
                qg = cap_of(g['band'], J)
                for d in (up, lo):
                    icheck(len(d) <= 2 * g['size'] // qg + 1,
                          'more than 2s/q+1 packs in a group summary')
        icheck(sum(g['size'] for g in groups) == tree.size[top],
              'groups do not partition the leaves under the path top')
        P = dict(top=top, nodes=nodes, groups=groups, merges=[], runs=[],
                 events=[], chain=None)
        T['paths'].append(P)

        # ---- chain phase: representatives are compared before merging
        chain = []
        before = oracle.count
        carried = []
        for j in sorted({g['band'] for g in groups}, reverse=True):
            prefix = [(gi, x) for gi, g in enumerate(groups)
                      if g['band'] >= j for x in g['keys']]
            aidx = {x: a for a, (_, x) in enumerate(prefix)}
            M = len(prefix)
            if 'drop_chain' in MUT:
                chain = []
            T['maxM'] = max(T['maxM'], M)
            B = K * (j + 1) ** 2
            bump(T['sumM'], j, M)
            if opts.shortcut and B >= 5 * M:
                mode = 'sort'
            elif opts.forecast in ('literal', 'both'):
                if M > opts.lit_cap:
                    raise TooBig(M)
                mode = opts.forecast
            elif M <= opts.dp_cap:
                mode = 'dp'
            elif opts.surrogate:
                mode = 'surrogate'
            else:
                raise TooBig(M)
            T['modes'][mode] = T['modes'].get(mode, 0) + 1
            F = (1 << B) if mode not in ('sort',) and B < 4096 else None
            if mode == 'literal':
                rec = LiteralRecords(M, len(chain), F)
            elif mode == 'both':
                rec = BothRecords(M, len(chain), F)
            elif mode == 'dp':
                keep = []
                if 'no_restart' in MUT:
                    keep = [(aidx[x], L, U) for x, L, U in carried]
                rec = DPRecords(M, len(chain), F, keep)
            else:
                rec = None
            run = dict(band=j, M=M, B=B, mode=mode, nkeys=0, start=None,
                       final=None)
            ridx = len(P['runs'])
            P['runs'].append(run)
            expect = None
            for gi, g in enumerate(groups):
                if g['band'] != j:
                    continue
                for x in g['keys']:
                    run['nkeys'] += 1
                    m = len(chain)
                    if rec is not None:
                        mass = rec.masses(aidx[x])
                        total = sum(mass)
                        icheck(total > 0, 'no record left')
                        if run['start'] is None:
                            run['start'] = total
                            icheck(total <= 2 ** (5 * M),
                                  'more than 2^(5M) records at a restart')
                        if expect is not None:
                            icheck(total == expect,
                                  'total mass after a miss is inconsistent')
                        marks = spill_marks(mass, total, F)
                        icheck(len(marks) < F, 'F or more marked slots')
                    elif mode == 'sort':
                        marks = range(m + 1)
                    else:                       # surrogate, flagged
                        r = m + 1 if F is None else min(F - 1, m + 1)
                        marks = sorted({((2 * t + 1) * (m + 1)) // (2 * r)
                                        for t in range(r)})
                    c0 = oracle.count
                    res = slot_search(x, chain, marks, oracle)
                    used = oracle.count - c0
                    icheck(used <= 2 * B, 'more than 2B comparisons for a key')
                    expect = None
                    if res[0]:
                        P['events'].append((x, gi, ridx, True, res[1], None, None))
                        chain.insert(res[1], x)
                        if rec is not None:
                            rec.hit(res[1])
                        if 'no_restart' in MUT:
                            i = res[1]
                            carried = [(y, L if L <= i else L + 1,
                                        U + 1 if U >= i else U)
                                       for y, L, U in carried]
                    else:
                        _, lo, hi = res
                        P['events'].append((x, gi, ridx, False, lo, hi,
                                            tuple(chain)))
                        if rec is not None:
                            inner = sum(mass[lo + 1:hi])
                            icheck((F - 1) * inner <= total,
                                  'a miss more than doubles the total mass')
                            rec.miss(aidx[x], lo, hi)
                            if 'no_boost' not in MUT:
                                expect = total + (F - 1) * inner
                        if 'no_restart' in MUT:
                            carried.append((x, lo + 1, hi - 1))
            if rec is not None:
                run['final'] = rec.total()
                icheck(run['final'] <= 2 ** (6 * M),
                      'final mass exceeds 2^(6M)')
                icheck(run['final'] <= run['start'] * 2 ** run['nkeys'],
                      'mass grew faster than doubling per arrival')
        P['chain'] = chain
        T['chain_comps'] += oracle.count - before

        # ---- merge phase: smallest two current sizes first
        before = oracle.count
        heap = [(g['size'], i, tree.mask[g['node']], g['up'], g['lo'])
                for i, g in enumerate(groups)]
        heapify(heap)
        serial = len(groups)
        while len(heap) > 1:
            s1, _, m1, u1, l1 = heappop(heap)
            s2, _, m2, u2, l2 = heappop(heap)
            s = s1 + s2
            j = band_of(s)
            ja = s.bit_length() - 1 if 'wrong_band' in MUT else j
            q = cap_of(ja, J)
            up = merge_dir(u1, u2, q, True, oracle)
            lo = merge_dir(l1, l2, q, False, oracle)
            bump(T['work'], j, s)
            bump(T['nmerge'], j, 1)
            P['merges'].append(dict(mask=m1 | m2, size=s, band=j, up=up, lo=lo))
            heappush(heap, (s, serial, m1 | m2,
                            [(p[0], p[1]) for p in up],
                            [(p[0], p[1]) for p in lo]))
            serial += 1
        summary[top] = (heap[0][3], heap[0][4])
        T['merge_comps'] += oracle.count - before

    # ---- "Accounting even on a comb": choice-independent size claims
    for j, v in T['inputs'].items():
        icheck(v <= 2 * n, f'input groups of band {j} exceed 2n')
    for j, v in T['work'].items():
        icheck(v <= 24 * n, f'merge sizes of band {j} exceed 24n')
    for j, v in T['nmerge'].items():
        icheck(v * 4 ** j <= 24 * n, f'more than 24n/4^j merges in band {j}')
    for j, v in T['keys'].items():
        icheck(v * cap_of(j, J) <= 12 * n, f'more than 12n/q keys in band {j}')
    for j, v in T['sumM'].items():
        icheck(v * cap_of(j, J) <= 12 * n * (J + 2),
              f'prefix lengths of band {j} exceed 12n(J+2)/q')
    return T


def comparison_constant(J, K):
    """Per-label constant derivable from the note's accounting.

    Merges: at most 24n/4^j merges in band j, two directions, a linear merge
    of two sorted pack lists costs fewer comparisons than input packs; the
    two children hold at most min(4^(j+1), 2 P_j) packs with
    P_j = 4^(j+1) (j < J) or max(12*2^j, 4^J) (j >= J).
    Chain: at most 12n/q_j keys in band j, at most 2B_j comparisons each.
    """
    cm = cc = 0.0
    for j in range(64):
        pj = 4 ** (j + 1) if j < J else max(12 * 2 ** j, 4 ** J)
        cm += 48 / 4 ** j * min(4 ** (j + 1), 2 * pj)
        cc += 12 / cap_of(j, J) * 2 * K * (j + 1) ** 2
    return cm, cc


# ------------------------------------------------ the proof's bookkeeping

def account(tree, T, oracle, rank, Wmask, marks, designated, exact=True):
    """Build Z for one hidden choice and assert every stated invariant.

    Returns dict(Z=bitmask, zround=, zboost=, pairs=).
    """
    n, J, K = tree.n, T['J'], T['K']
    INF = n
    N = len(tree.mask)
    price = [-1] * N
    for v in range(N - 1, -1, -1):
        if tree.size[v] == 1:
            x = tree.mask[v].bit_length() - 1
            price[v] = rank[x] if Wmask >> x & 1 else -1
        else:
            price[v] = max(price[c] for c in tree.children[v])
    fm = [-1] * N
    for v in range(N):
        fm[v] = v if v in marks else (fm[tree.parent[v]] if tree.parent[v] >= 0 else -1)
    for v in range(1, N):
        icheck(price[v] <= price[tree.parent[v]], 'prices decrease upwards')
    S = {}
    for y in designated:
        f = fm[tree.leafnode[y]]
        check(not Wmask >> y & 1 and f >= 0 and price[f] < rank[y],
              'designation is not admissible')
        S[y] = f
    by_mark = {}
    for y, f in S.items():
        by_mark.setdefault(f, []).append(y)
    Z = 0
    zround = zboost = pairs = nstraddle = 0

    for P in T['paths']:
        top, groups = P['top'], P['groups']
        gp = [price[fm[g['attach']]] if fm[g['attach']] >= 0 else INF
              for g in groups]
        icheck(all(gp[i] <= gp[i + 1] for i in range(len(gp) - 1)),
              'group prices not monotone in attachment order')
        # ---- chain: boosted misses and links
        link = {}
        boosts = [0] * len(P['runs'])
        for x, gi, ridx, hit, lo, hi, snap in P['events']:
            p = gp[gi]
            if hit:
                link[x] = x
                continue
            h = sum(1 for c in snap if rank[c] <= p)
            if lo < h < hi:
                boosts[ridx] += 1
                if 'skip_exception' in MUT:
                    link[x] = None
                    continue
                g = groups[gi]
                for d in (g['up'], g['lo']):
                    for pk in d:
                        if pk[0] == x:
                            icheck(len(pk[1]) <= cap_of(g['band'], J),
                                  'charged pack above capacity')
                            for z in pk[1]:
                                if not Z >> z & 1:
                                    Z |= 1 << z
                                    zboost += 1
                link[x] = None
            elif rank[x] <= p:
                icheck(1 <= hi <= len(snap), 'no upper link member')
                c = snap[hi - 1]
                icheck(rank[x] < rank[c] <= p, 'upper link is not below price')
                icheck(oracle.knows(x, c), 'upper link was never compared')
                link[x] = c
            else:
                icheck(0 <= lo < len(snap), 'no lower link member')
                c = snap[lo]
                icheck(p < rank[c] < rank[x], 'lower link is not above price')
                icheck(oracle.knows(x, c), 'lower link was never compared')
                link[x] = c
        for r, b in zip(P['runs'], boosts):
            if r['mode'] in ('dp', 'literal', 'both'):
                icheck(b * r['B'] <= 6 * r['M'],
                      'truthful record boosted more than 6M/B times')
                icheck((1 << (b * r['B'])) <= r['final'],
                      'truthful record heavier than the total mass')
            elif r['mode'] == 'sort':
                icheck(b == 0, 'boost in the all-slots-marked regime')
        chain = P['chain']
        cpos = {x: i for i, x in enumerate(chain)}
        icheck(all(rank[chain[i]] < rank[chain[i + 1]]
                  for i in range(len(chain) - 1)), 'chain is not sorted')
        icheck(all(oracle.knows(chain[i], chain[i + 1])
                  for i in range(len(chain) - 1)), 'chain is not certified')

        # ---- desired pairs whose mark lies on this path
        todo = [u for u in P['nodes'] if u in by_mark]
        if todo and not ONLY_FINAL:
            arep, drep, home = {}, {}, {}
            for gi, g in enumerate(groups):
                for rep, mem in g['up']:
                    for x in mem:
                        arep[x], home[x] = rep, gi
                for rep, mem in g['lo']:
                    for x in mem:
                        drep[x] = rep
            for u in todo:
                ys = [y for y in by_mark[u] if not Z >> y & 1]
                if not ys:
                    continue
                best = -1
                for b in bits(tree.mask[u] & Wmask & ~Z):
                    a = arep[b]
                    icheck(rank[b] <= rank[a] <= gp[home[b]] <= price[u],
                          'b <= a <= price(U) <= price(S(y)) fails')
                    icheck(link[a] is not None, 'upper key has no link')
                    icheck(link[a] in cpos, 'upper link left the chain')
                    icheck(rank[a] <= rank[link[a]] <= gp[home[b]],
                          'upper link above price')
                    best = max(best, cpos[link[a]])
                    pairs += len(ys)
                for y in ys:
                    d = drep[y]
                    icheck(gp[home[y]] == price[u] < rank[d] <= rank[y],
                          'price(V) < d <= y fails')
                    icheck(link[d] is not None, 'lower key has no link')
                    icheck(link[d] in cpos, 'lower link left the chain')
                    icheck(price[u] < rank[link[d]] <= rank[d],
                          'lower link below price')
                    icheck(best < cpos[link[d]], 'links out of order in chain')

        # ---- merges: at most two straddling packs each
        E = [y for y in bits(tree.mask[top]) if y in S and
             tree.size[S[y]] > tree.size[top]]
        icheck(len({S[y] for y in E}) <= 1, 'exported outsiders disagree on mark')
        lowcut = price[S[E[0]]] if E else None
        for mg in P['merges']:
            q = cap_of(mg['band'], J)
            upcut = max((rank[b] for b in bits(mg['mask'] & Wmask)), default=-1)
            for upper, packs, cut in ((True, mg['up'], upcut),
                                      (False, mg['lo'],
                                       upcut if 'lower_cut_upper' in MUT else lowcut)):
                icheck(len(packs) <= 2 * mg['size'] // q + 1,
                      'more than 2s/q+1 packs')
                tot = 0
                for rep, mem, reps in packs:
                    icheck(len(mem) <= q, 'pack above capacity')
                    tot += len(mem)
                icheck(tot == mg['size'], 'packs do not partition the merge')
                if cut is None:
                    continue
                if 'strict_straddle' in MUT:
                    bad = [pk for pk in packs
                           if any(rank[r] < cut for r in pk[2]) and
                           any(rank[r] >= cut for r in pk[2])]
                else:
                    bad = [pk for pk in packs
                           if any(rank[r] <= cut for r in pk[2]) and
                           any(rank[r] > cut for r in pk[2])]
                icheck(len(bad) <= 1, 'two straddling packs in one merge')
                if bad:
                    icheck(q > 1, 'a pack straddles at capacity one')
                    nstraddle += 1
                    if 'no_discard' not in MUT:
                        for z in bad[0][1]:
                            if not Z >> z & 1:
                                Z |= 1 << z
                                zround += 1
                if upper:
                    for rep, mem, reps in packs:
                        for b in mem:
                            if Wmask >> b & 1 and not Z >> b & 1:
                                icheck(rank[b] <= rank[rep] <= cut,
                                      'surviving winner above the upper cut')
                else:
                    live = [y for y in E if mg['mask'] >> y & 1 and not Z >> y & 1]
                    if live:
                        ys = set(live)
                        for rep, mem, reps in packs:
                            for y in mem:
                                if y in ys:
                                    icheck(cut < rank[rep] <= rank[y],
                                          'surviving outsider at or below the lower cut')

    # ---- the note's two charges
    icheck(zround * 2 ** J <= 96 * n, 'straddle charge exceeds 96n/2^J')
    if exact:
        icheck(zboost * K <= 288 * n * (J + 2),
              'boost charge exceeds 288n(J+2)/K')
    return dict(Z=Z, zround=zround, zboost=zboost, pairs=pairs,
                nstraddle=nstraddle, S=S)


def check_guarantee(tree, below, Wmask, acc):
    """b < y follows by transitivity for all desired pairs outside Z."""
    Z, miss = acc['Z'], 0
    for y, f in acc['S'].items():
        if Z >> y & 1:
            continue
        need = tree.mask[f] & Wmask & ~Z
        check(need & ~below[y] == 0,
              lambda: f'pair not certified: y={y} b in {list(bits(need & ~below[y]))}')
        miss += 1
    return miss


# ------------------------------------------------------- lemma-only tests

def fam_star(n, rng):
    return []


def fam_comb(n, rng):
    p = list(range(n))
    rng.shuffle(p)
    out, m = [], 0
    for x in p:
        m |= 1 << x
        out.append(m)
    return out


def fam_fatcomb(n, rng):
    p = list(range(n))
    rng.shuffle(p)
    out, m, i = [], 0, 0
    while i < n:
        t = rng.randint(1, 5)
        blk = 0
        for x in p[i:i + t]:
            blk |= 1 << x
        out.append(blk)
        m |= blk
        out.append(m)
        i += t
    return out


def fam_balanced(n, rng):
    p = list(range(n))
    rng.shuffle(p)
    out = []

    def rec(lo, hi):
        if hi - lo < 2:
            return
        out.append(sum(1 << x for x in p[lo:hi]))
        mid = (lo + hi) // 2
        rec(lo, mid)
        rec(mid, hi)
    rec(0, n)
    return out


def fam_random(n, rng):
    p = list(range(n))
    rng.shuffle(p)
    out = []

    def rec(lo, hi):
        if hi - lo < 2:
            return
        out.append(sum(1 << x for x in p[lo:hi]))
        parts = rng.randint(2, min(5, hi - lo))
        cuts = sorted(rng.sample(range(lo + 1, hi), parts - 1))
        for a, b in zip([lo] + cuts, cuts + [hi]):
            rec(a, b)
    rec(0, n)
    return out


def fam_clusters(n, rng):
    p = list(range(n))
    rng.shuffle(p)
    t = max(2, int(round(n ** 0.5)))
    return [sum(1 << x for x in p[i:i + t]) for i in range(0, n, t)]


FAMS = dict(star=fam_star, comb=fam_comb, fatcomb=fam_fatcomb,
            balanced=fam_balanced, random=fam_random, clusters=fam_clusters)


def order_rank(tree, kind, rng):
    n = tree.n
    if kind == 'random':
        order = list(range(n))
        rng.shuffle(order)
    elif kind == 'along':
        order = tree.dfs_leaves()
    elif kind == 'against':
        order = tree.dfs_leaves()[::-1]
    else:
        raise ValueError(kind)
    rank = [0] * n
    for i, x in enumerate(order):
        rank[x] = i
    return rank


def hidden_choices(tree, rank, rng, count):
    """Winner sets, marks and designations in several styles."""
    n, N = tree.n, len(tree.mask)
    internal = [v for v in range(N) if tree.size[v] > 1]
    out = []
    for c in range(count):
        style = c % 5
        marks = {v for v in internal if rng.random() < rng.choice([.15, .4, .8])}
        if rng.random() < .7:
            marks.add(0)
        if style == 0:      # biased to cheap labels
            W = [x for x in range(n) if rng.random() < .7 * (1 - rank[x] / n) ** 3]
        elif style == 1:    # threshold: winners first
            th = rng.randint(0, n)
            W = [x for x in range(n) if rank[x] < th]
        elif style == 2:    # uniform
            W = [x for x in range(n) if rng.random() < .5]
        elif style == 3:    # winners are the dearest labels: losers first
            th = rng.randint(0, n)
            W = [x for x in range(n) if rank[x] >= th]
        else:               # greedy of a random laminar matroid, tight marks
            caps = {v: rng.randint(0, tree.size[v]) for v in internal}
            cnt = {v: 0 for v in internal}
            W = []
            for x in sorted(range(n), key=rank.__getitem__):
                anc, v = [], tree.parent[tree.leafnode[x]]
                while v >= 0:
                    anc.append(v)
                    v = tree.parent[v]
                if all(cnt[v] < caps[v] for v in anc):
                    W.append(x)
                    for v in anc:
                        cnt[v] += 1
            marks = {v for v in internal if cnt[v] == caps[v]}
        Wmask = sum(1 << x for x in W)
        out.append((Wmask, marks, rng.choice([1.0, 1.0, .5])))
    return out


def eligible(tree, rank, Wmask, marks):
    N = len(tree.mask)
    fm = [-1] * N
    for v in range(N):
        fm[v] = v if v in marks else (fm[tree.parent[v]] if tree.parent[v] >= 0 else -1)
    out = []
    for y in range(tree.n):
        if Wmask >> y & 1:
            continue
        f = fm[tree.leafnode[y]]
        if f < 0:
            continue
        if all(rank[b] < rank[y] for b in bits(tree.mask[f] & Wmask)):
            out.append(y)
    return out


def lemma_case(n, fam, okind, J, K, rng, opts, choices=6, all_choices=False,
               rank=None):
    tree = Tree(n, FAMS[fam](n, rng))
    if rank is None:
        rank = order_rank(tree, okind, rng)
    oracle = Oracle(rank)
    T = run_tree(tree, oracle, J, K, opts)
    cm, cc = comparison_constant(J, K)
    check(T['merge_comps'] <= cm * n, 'merge comparisons above the constant')
    check(T['chain_comps'] <= cc * n, 'chain comparisons above the constant')
    below = closure_below(n, rank, oracle.edges())
    exact = 'surrogate' not in T['modes']
    st = dict(n=n, comps=oracle.count, zmax=0, zround=0, zboost=0, pairs=0,
              choices=0, modes=T['modes'], straddles=0, maxM=T['maxM'])
    if all_choices:
        internal = [v for v in range(len(tree.mask)) if tree.size[v] > 1]
        gen = ((W, {v for i, v in enumerate(internal) if mk >> i & 1}, 1.0)
               for W in range(1 << n) for mk in range(1 << len(internal)))
    else:
        gen = hidden_choices(tree, rank, rng, choices)
    for Wmask, marks, frac in gen:
        el = eligible(tree, rank, Wmask, marks)
        des = [y for y in el if frac >= 1 or rng.random() < frac]
        acc = account(tree, T, oracle, rank, Wmask, marks, des, exact)
        check_guarantee(tree, below, Wmask, acc)
        z = acc['Z'].bit_count()
        st['zmax'] = max(st['zmax'], z)
        st['zround'] = max(st['zround'], acc['zround'])
        st['zboost'] = max(st['zboost'], acc['zboost'])
        st['pairs'] += acc['pairs']
        st['straddles'] += acc['nstraddle']
        st['choices'] += 1
    return st


# ------------------------------------------------------------- matroids

class QuotaMatroid:
    """Independent sets: all quotas of all k laminar systems hold."""

    def __init__(self, n, systems, name='', how=''):
        self.n, self.k, self.name, self.how = n, len(systems), name, how
        self.systems = [dict(s) for s in systems]
        self.q = []
        for s in self.systems:
            items = sorted(s.items(), key=lambda kv: (kv[0].bit_count(), kv[0]))
            memb = [[] for _ in range(n)]
            for qi, (mask, _) in enumerate(items):
                for x in bits(mask):
                    memb[x].append(qi)
            self.q.append((items, memb))
        self._trees = None
        self.rank = None

    def trees(self):
        if self._trees is None:
            self._trees = [Tree(self.n, list(s)) for s in self.systems]
        return self._trees

    def indep(self, mask):
        return all((mask & s).bit_count() <= c
                   for sysd in self.systems for s, c in sysd.items())

    def greedy(self, order):
        cnt = [[0] * len(items) for items, _ in self.q]
        G = 0
        for x in order:
            ok = True
            for t, (items, memb) in enumerate(self.q):
                ct = cnt[t]
                for qi in memb[x]:
                    if ct[qi] >= items[qi][1]:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                G |= 1 << x
                for t, (items, memb) in enumerate(self.q):
                    ct = cnt[t]
                    for qi in memb[x]:
                        ct[qi] += 1
        return G, cnt

    # brute force, small n only
    def brute(self):
        n = self.n
        ind = [self.indep(m) for m in range(1 << n)]
        return ind

    def is_matroid(self):
        n = self.n
        ind = self.brute()
        if not ind[0]:
            return False
        by = {}
        for m in range(1 << n):
            if ind[m]:
                by.setdefault(m.bit_count(), []).append(m)
        for sz, small in by.items():
            for big in by.get(sz + 1, []):
                for i in small:
                    if not any(ind[i | 1 << e] for e in bits(big & ~i)):
                        return False
        return True

    def is_laminar_matroid(self):
        """Fife-Oxley: laminar iff intersecting circuits have nested closures."""
        n = self.n
        ind = self.brute()
        rk = [0] * (1 << n)
        for m in range(1, 1 << n):
            rk[m] = m.bit_count() if ind[m] else max(rk[m & ~(1 << e)] for e in bits(m))
        circ = [m for m in range(1, 1 << n) if not ind[m] and
                all(ind[m & ~(1 << e)] for e in bits(m))]
        cl = {c: sum(1 << e for e in range(n) if rk[c | 1 << e] == rk[c])
              for c in circ}
        for a in circ:
            for b in circ:
                if a & b and cl[a] & ~cl[b] and cl[b] & ~cl[a]:
                    return False
        return True


def pad(systems, k, rng=None):
    systems = [dict(s) for s in systems]
    while len(systems) < k:
        systems.append({})
    if rng is not None:
        rng.shuffle(systems)
    return systems


def blk_lines(p):
    """p three-point lines through one point, rank 3 (p=2: the note's copy)."""
    n = 1 + 2 * p
    full = (1 << n) - 1
    return n, [{1 | 1 << (2 * i + 1) | 1 << (2 * i + 2): 2, full: 3}
               for i in range(p)], 3


def blk_uniform(m, r):
    return m, [{(1 << m) - 1: r}], r


def blk_laminar(m, rng, shape=None, loops=0.0):
    fam = FAMS[shape or rng.choice(['comb', 'balanced', 'random', 'fatcomb'])](m, rng)
    q = {}
    for s in fam + [(1 << m) - 1]:
        c = s.bit_count()
        q[s] = max(1, min(c, int(c * rng.uniform(.3, .8)) + rng.randint(0, 1)))
    for x in range(m):
        if rng.random() < loops:
            q[1 << x] = 0
    M = QuotaMatroid(m, [q])
    r = M.greedy(range(m))[0].bit_count()
    return m, [q], r


def search_blocks(k, rng, tries, sizes=(5, 6, 7)):
    """Random k-system quota sets that brute force proves to be matroids
    and Fife-Oxley proves non-laminar."""
    found, tested, matroids = [], 0, 0
    for _ in range(tries):
        m = rng.choice(sizes)
        systems = []
        r = rng.randint(3, 4)
        for _t in range(k):
            p = list(range(m))
            rng.shuffle(p)
            q, i = {}, 0
            while m - i >= 3 and rng.random() < .8:
                a = rng.randint(3, min(4, m - i))
                q[sum(1 << x for x in p[i:i + a])] = rng.randint(a - 2, a - 1)
                i += a
            q[(1 << m) - 1] = r
            systems.append(q)
        M = QuotaMatroid(m, systems)
        tested += 1
        if not M.is_matroid():
            continue
        matroids += 1
        if M.is_laminar_matroid():
            continue
        rk = M.greedy(range(m))[0].bit_count()
        found.append((m, systems, rk))
    return found, tested, matroids


def compose(blocks, k, rng, shape, name):
    """Direct sums and truncations of blocks.  Both operations preserve
    matroids, and a truncation is one quota on a union of whole blocks, so
    every system stays laminar.  Truncation caps never go below 3 or the
    largest block rank, so non-laminar blocks survive as restrictions."""
    def shifted(blk, off):
        m, systems, r = blk
        return [{s << off: c for s, c in sysd.items()} for sysd in pad(systems, k, rng)]

    def trunc(systems, mask, r, lo):
        cap = rng.randint(max(lo, r - 3), r) if r > lo else r
        which = [t for t in range(k) if rng.random() < .6] or [rng.randrange(k)]
        for t in which:
            systems[t][mask] = min(cap, systems[t].get(mask, cap))
        return cap

    systems = [{} for _ in range(k)]
    off = 0
    if shape == 'balanced':
        def rec(bl):
            nonlocal off
            if len(bl) == 1:
                o = off
                for t, d in enumerate(shifted(bl[0], o)):
                    systems[t].update(d)
                off += bl[0][0]
                return ((1 << bl[0][0]) - 1) << o, bl[0][2], bl[0][2]
            h = len(bl) // 2
            m1, r1, b1 = rec(bl[:h])
            m2, r2, b2 = rec(bl[h:])
            mask, r, big = m1 | m2, r1 + r2, max(b1, b2)
            if rng.random() < .8:
                r = trunc(systems, mask, r, max(3, big))
            return mask, r, big
        rec(blocks)
    else:
        mask, r, big = 0, 0, 0
        for i, blk in enumerate(blocks):
            for t, d in enumerate(shifted(blk, off)):
                systems[t].update(d)
            mask |= ((1 << blk[0]) - 1) << off
            off += blk[0]
            r += blk[2]
            big = max(big, blk[2])
            if i and (shape == 'comb' or i == len(blocks) - 1):
                r = trunc(systems, mask, r, max(3, big))
    return QuotaMatroid(off, systems, name,
                        'direct sums and truncations of verified blocks')


def note_example(t):
    """TREE_PRICES.md 'Why circuit coverage helps': t copies, two trees,
    truncated to rank 2t+1 by a root quota when t >= 2."""
    n = 5 * t
    full = (1 << n) - 1
    s1, s2 = {}, {}
    for i in range(t):
        o = 5 * i                       # a, b, a+b, c, a+c
        s1[0b00111 << o] = 2
        s2[(0b11001) << o] = 2
        s1[0b11111 << o] = 3
        s2[0b11111 << o] = 3
    if t >= 2:
        s1[full] = 2 * t + 1
        s2[full] = 2 * t + 1
    return QuotaMatroid(n, [s1, s2], f'note-example(t={t})',
                        'the note\'s truncated sum of rank-3 copies')


def run_matroid(M, rank, J, K, opts, rng, n_ext=3, all_ext=False, delta=None):
    """Whole predictor on one weighted matroid; asserts the note's claims."""
    n, k = M.n, M.k
    order = sorted(range(n), key=rank.__getitem__)
    G, cnt = M.greedy(order)
    r = G.bit_count()
    trees = M.trees()
    # tight quotas, smallest tight quota per outsider, fundamental circuits
    St = []
    for t, (items, memb) in enumerate(M.q):
        row = {}
        for y in range(n):
            if G >> y & 1:
                continue
            for qi in memb[y]:                 # sorted by size
                if cnt[t][qi] == items[qi][1]:
                    row[y] = items[qi][0]
                    break
        St.append(row)
    assign = {}
    circ = {}
    for y in range(n):
        if G >> y & 1:
            continue
        have = [t for t in range(k) if y in St[t]]
        check(have, 'outsider with no tight quota: G is not a basis')
        C = G
        for t in have:
            C &= St[t][y]
        circ[y] = C                             # C(y) - y
        check(all(rank[b] < rank[y] for b in bits(C)),
              'fundamental circuit has a dearer winner')
        ok = [t for t in have if G & St[t][y] == C]
        check(ok, lambda: f'no system whose smallest tight quota around {y} '
                          'has exactly the circuit as winners')
        assign[y] = ok[0]
    Zu, comps = 0, 0
    union_edges = set()
    cm, cc = comparison_constant(J, K)
    st = dict(n=n, k=k, r=r, zround=0, zboost=0, modes={}, maxM=0)
    for t in range(k):
        tree = trees[t]
        oracle = Oracle(rank)
        T = run_tree(tree, oracle, J, K, opts)
        check(T['merge_comps'] <= cm * n, 'merge comparisons above the constant')
        check(T['chain_comps'] <= cc * n, 'chain comparisons above the constant')
        items = M.q[t][0]
        marks = {tree.idx[mask] for qi, (mask, c) in enumerate(items)
                 if cnt[t][qi] == c}
        des = [y for y, tt in assign.items() if tt == t]
        for y in des:
            check(tree.idx[St[t][y]] in marks, 'smallest tight quota unmarked')
        exact = 'surrogate' not in T['modes']
        acc = account(tree, T, oracle, rank, G, marks, des, exact)
        for y in des:
            check(tree.mask[acc['S'][y]] == St[t][y], 'S(y) is not the smallest tight quota')
        check_guarantee(tree, closure_below(n, rank, oracle.edges()), G, acc)
        if delta is not None:
            check(acc['Z'].bit_count() <= delta * n, '|Z| exceeds delta n')
        Zu |= acc['Z']
        comps += oracle.count
        union_edges.update(oracle.edges())
        st['zround'] += acc['zround']
        st['zboost'] += acc['zboost']
        st['maxM'] = max(st['maxM'], T['maxM'])
        for mname, c in T['modes'].items():
            st['modes'][mname] = st['modes'].get(mname, 0) + c
    check(comps <= k * (cm + cc) * n, 'comparisons above k C(J,K) n')
    below = closure_below(n, rank, union_edges)
    for y, C in circ.items():
        if not Zu >> y & 1:
            check(C & ~Zu & ~below[y] == 0,
                  'an exchange outside Z is not certified')
    z = Zu.bit_count()
    succ = [[] for _ in range(n)]
    indeg0 = [0] * n
    for lo, hi in union_edges:
        succ[lo].append(hi)
        indeg0[hi] += 1

    def extension(prio):
        indeg = indeg0[:]
        heap = [(prio(x), x) for x in range(n) if not indeg[x]]
        heapify(heap)
        out = []
        while heap:
            _, x = heappop(heap)
            out.append(x)
            for y in succ[x]:
                indeg[y] -= 1
                if not indeg[y]:
                    heappush(heap, (prio(y), y))
        check(len(out) == n, 'comparison graph has a cycle')
        return out

    def judge(ext):
        H, _ = M.greedy(ext)
        check(H.bit_count() == r, 'H is not rank sized')
        d = (G & ~H).bit_count()
        check(d <= z, lambda: f'|G-H|={d} exceeds |Z|={z}')
        if delta is not None:
            check(d <= k * delta * n, '|G-H| exceeds k delta n')
        return d

    worst = 0
    exts = [extension(lambda x: (G >> x & 1, -rank[x])),     # outsiders first
            extension(lambda x: -rank[x])]                    # dearest first
    for _ in range(n_ext):
        pr = [rng.random() for _ in range(n)]
        exts.append(extension(pr.__getitem__))
    for e in exts:
        worst = max(worst, judge(e))
    n_all = 0
    if all_ext:
        indeg = indeg0[:]
        cur = []

        def rec():
            nonlocal worst, n_all
            if n_all >= 3000:
                return
            if len(cur) == n:
                n_all += 1
                worst = max(worst, judge(cur))
                return
            for x in range(n):
                if indeg[x] == 0:
                    indeg[x] = -1
                    for y in succ[x]:
                        indeg[y] -= 1
                    cur.append(x)
                    rec()
                    cur.pop()
                    for y in succ[x]:
                        indeg[y] += 1
                    indeg[x] = 0
        rec()
    st.update(z=z, comps=comps, mistakes=worst, exts=len(exts) + n_all)
    return st


def matroid_rank_order(M, kind, rng):
    n = M.n
    if kind == 'random':
        order = list(range(n))
        rng.shuffle(order)
    elif kind == 'along':
        order = M.trees()[0].dfs_leaves()
    elif kind == 'against':
        order = M.trees()[0].dfs_leaves()[::-1]
    else:
        p = list(range(n))
        rng.shuffle(p)
        B, _ = M.greedy(p)
        ins = [x for x in p if B >> x & 1]
        outs = [x for x in p if not B >> x & 1]
        order = ins + outs if kind == 'winners' else outs + ins
    rank = [0] * n
    for i, x in enumerate(order):
        rank[x] = i
    return rank


ORDERS = ['random', 'along', 'against', 'winners', 'losers']


# ---------------------------------------------------------- test suites

def selftest_forecast(rng, trials):
    """literal == dp on random hit/miss histories; all slots marked if B>=5M."""
    for _ in range(trials):
        M = rng.randint(1, 5)
        m0 = rng.randint(0, M - 1)
        B = rng.randint(1, 3)
        F = 1 << B
        rec = BothRecords(M, m0, F)
        arrivals = rng.sample(range(M), rng.randint(1, M - m0))
        for ax in arrivals:
            mass = rec.masses(ax)
            total = sum(mass)
            if total == 0:
                break
            marks = spill_marks(mass, total, F)
            check(len(marks) < F, 'F or more marks')
            i = rng.randint(0, rec.a.m)
            if i in marks:
                rec.hit(i)
            else:
                lo = max([t for t in marks if t < i], default=-1)
                hi = min([t for t in marks if t > i], default=rec.a.m + 1)
                check((F - 1) * sum(mass[lo + 1:hi]) <= total, 'doubling')
                rec.miss(ax, lo, hi)
        rec.total()
    for _ in range(trials // 4):
        M = rng.randint(1, 6)
        m0 = rng.randint(0, M - 1)
        rec = DPRecords(M, m0, 1 << (5 * M))
        for ax in rng.sample(range(M), M - m0):
            mass = rec.masses(ax)
            check(spill_marks(mass, sum(mass), 1 << (5 * M)) == list(range(rec.m + 1)),
                  'B >= 5M does not mark every slot')
            rec.hit(rng.randint(0, rec.m))


def agg(rows, st):
    rows.append(st)


def suite_tiny_lemma(rng, quick, log):
    """All orders, all winner sets and all mark sets, literal records."""
    t0 = time.time()
    cases = pairs = 0
    opts = Opts(forecast='both', lit_cap=5)
    for n in (2, 3, 4) if quick else (2, 3, 4, 5):
        for fam in ('star', 'comb', 'balanced', 'random'):
            for J, K in ((0, 1), (0, 2), (1, 1), (2, 3)):
                perms = list(itertools.permutations(range(n)))
                if n == 5:
                    perms = rng.sample(perms, 12)
                tr = random.Random(rng.random())
                for perm in perms:
                    st = lemma_case(n, fam, None, J, K, random.Random(tr.random()),
                                    opts, all_choices=(n <= 4), rank=list(perm),
                                    choices=40)
                    cases += st['choices']
                    pairs += st['pairs']
    log(f'tiny lemma (literal+dp records, all orders n<=4, all W and marks): '
        f'{cases} hidden choices, {pairs} desired pairs, {time.time()-t0:.0f}s')


def suite_lemma(rng, quick, log):
    """Exact forecast regime on arbitrary trees and hidden choices."""
    t0 = time.time()
    tot = dict(cases=0, choices=0, pairs=0, skipped=0, straddles=0)
    worst = {}
    grid = [(0, 1), (0, 2), (1, 1), (1, 3), (2, 2), (3, 1), (0, 7), (3, 8)]
    reps = 2 if quick else 6
    opts = Opts(forecast='dp', dp_cap=22 if quick else 30, shortcut=True)
    for J, K in grid:
        for fam in FAMS:
            for okind in ('random', 'along', 'against'):
                for _ in range(reps):
                    n = rng.choice([6, 9, 13, 17, 24, 31, 40, 56])
                    try:
                        st = lemma_case(n, fam, okind, J, K, rng, opts, choices=10)
                    except TooBig:
                        tot['skipped'] += 1
                        continue
                    tot['cases'] += 1
                    tot['choices'] += st['choices']
                    tot['pairs'] += st['pairs']
                    tot['straddles'] += st['straddles']
                    w = worst.setdefault((J, K), [0.0, 0.0, 0.0, 0])
                    w[0] = max(w[0], st['zround'] / n)
                    w[1] = max(w[1], st['zboost'] / n)
                    w[2] = max(w[2], st['comps'] / n)
                    w[3] = max(w[3], st['maxM'])
    log(f'lemma, exact records (dp), n<=56: {tot}, {time.time()-t0:.0f}s')
    log('   J  K  max|Zround|/n  max|Zboost|/n  max comps/n  max M')
    for (J, K), w in sorted(worst.items()):
        log(f'  {J:2d} {K:2d}  {w[0]:12.3f}  {w[1]:12.3f}  {w[2]:10.1f}  {w[3]:5d}')


def small_matroids(rng, quick, log):
    """Brute-force verified instances."""
    out = []
    n, s, r = blk_lines(2)
    out.append(QuotaMatroid(n, s, 'note-copy(5)', 'brute force'))
    n, s, r = blk_lines(3)
    out.append(QuotaMatroid(n, s, 'three-lines(7)', 'brute force'))
    out.append(note_example(2))
    out[-1].how = 'brute force'
    out.append(QuotaMatroid(5, [{31: 2}], 'U(2,5)', 'brute force'))
    for i in range(3):
        m, s, r = blk_laminar(rng.choice([5, 6, 7, 8]), rng, loops=.15)
        out.append(QuotaMatroid(m, s, f'laminar-small-{i}', 'brute force'))
    pools = {}
    for k in (2, 3):
        found, tested, mats = search_blocks(k, rng, 150 if quick else 500)
        pools[k] = found
        log(f'random search k={k}: {tested} quota sets, {mats} matroids, '
            f'{len(found)} non-laminar kept')
        for i, (m, s, r) in enumerate(found[:6]):
            out.append(QuotaMatroid(m, s, f'searched-k{k}-{i}', 'brute force'))
    nl = 0
    for M in out:
        check(M.is_matroid(), f'{M.name} is not a matroid')
        M.laminar = M.is_laminar_matroid()
        nl += not M.laminar
    check(not out[0].laminar and not out[1].laminar and not out[2].laminar,
          'hand-made blocks should be non-laminar')
    log(f'{len(out)} brute-force verified small matroids, {nl} non-laminar '
        '(Fife-Oxley closure test)')
    return out, pools


def suite_small_matroids(mats, rng, quick, log):
    t0 = time.time()
    runs = exts = 0
    worst = 0
    opts = Opts(forecast='dp', dp_cap=30)
    for M in mats:
        n = M.n
        for J, K in ((0, 1), (0, 2), (1, 1), (1, 4), (2, 2)):
            if n <= 5:
                ranks = [list(p) for p in itertools.permutations(range(n))]
                if quick:
                    ranks = rng.sample(ranks, 30)
            else:
                ranks = [matroid_rank_order(M, kd, rng) for kd in ORDERS
                         for _ in range(2 if quick else 6)]
            for rank in ranks:
                st = run_matroid(M, rank, J, K, opts, rng, n_ext=2,
                                 all_ext=(n <= 7))
                runs += 1
                exts += st['exts']
                worst = max(worst, st['mistakes'])
    log(f'small matroids end to end: {runs} runs (all orders for n<=5), '
        f'{exts} linear extensions judged, max |G-H| = {worst}, '
        f'{time.time()-t0:.0f}s')


def big_matroid(k, n, rng, pools, shape):
    if k == 1:
        m, s, r = blk_laminar(n, rng, shape={'comb': 'comb', 'flat': 'clusters',
                                             'balanced': 'balanced'}[shape])
        return QuotaMatroid(m, s, f'laminar-{shape}',
                            'laminar matroid (closed form)')
    blocks = []
    total = 0
    while total < n:
        c = rng.random()
        if c < .45:
            b = blk_lines(k if rng.random() < .7 else 2)
        elif c < .65 and pools.get(k):
            b = rng.choice(pools[k])
        elif c < .8 and k == 3 and pools.get(2):
            b = rng.choice(pools[2])
        elif c < .9:
            m = rng.randint(2, 6)
            b = blk_uniform(m, rng.randint(1, m - 1))
        else:
            b = blk_laminar(rng.randint(3, 9), rng)
        blocks.append(b)
        total += b[0]
    return compose(blocks, k, rng, shape, f'compose-{shape}')


def suite_mid_matroids(rng, pools, quick, log):
    """Composite matroids in the exact forecast regime (small J, K)."""
    t0 = time.time()
    res = {}
    skipped = 0
    opts = Opts(forecast='dp', dp_cap=22 if quick else 30)
    for k in (1, 2, 3):
        for J, K in ((0, 1), (0, 2), (1, 1), (1, 3), (2, 2), (3, 2), (0, 7)):
            for shape in ('comb', 'flat', 'balanced'):
                for okind in ORDERS:
                    for _ in range(1 if quick else 2):
                        n = rng.choice([12, 18, 26, 36])
                        M = big_matroid(k, n, rng, pools, shape)
                        rank = matroid_rank_order(M, okind, rng)
                        try:
                            st = run_matroid(M, rank, J, K, opts, rng)
                        except TooBig:
                            skipped += 1
                            continue
                        w = res.setdefault((k, J, K), [0, 0.0, 0.0, 0.0, 0])
                        w[0] += 1
                        w[1] = max(w[1], st['mistakes'] / st['n'])
                        w[2] = max(w[2], st['z'] / st['n'])
                        w[3] = max(w[3], st['comps'] / st['n'])
                        w[4] = max(w[4], st['maxM'])
    log(f'composite matroids, exact records (dp), n<=45: skipped {skipped} '
        f'runs with M above the dp cap, {time.time()-t0:.0f}s')
    log('  k  J  K  runs  max|G-H|/n  max|Z|/n  max comps/n  max M')
    for (k, J, K), w in sorted(res.items()):
        log(f'  {k} {J:2d} {K:2d}  {w[0]:4d}  {w[1]:9.3f}  {w[2]:8.3f}  '
            f'{w[3]:10.1f}  {w[4]:5d}')


def note_params(delta):
    J = 0
    while 96 / 2 ** J > delta / 2:
        J += 1
    K = math.ceil(288 * (J + 2) / (delta / 2))
    return J, K


def suite_scaling(rng, pools, quick, log):
    """comparisons/n and mistakes/n over a factor >= 16 in n."""
    sizes = [80, 160, 320, 640, 1280] if not quick else [40, 80, 160, 320, 640]
    log('scaling tables: each cell is the worst over orders '
        f'{ORDERS} x shapes (comb, flat, balanced)')
    plans = []
    for k in (1, 2, 3):
        d = 1 / (96 * k)
        J, K = note_params(d)
        plans.append((f"note's delta=1/{96*k}", k, J, K, False, d))
    for k in (1, 2, 3):
        plans.append(('rounding on, K huge (all slots marked)', k, 1, 10 ** 7, False, None))
    plans.append(('rounding on, K huge (all slots marked)', 2, 3, 10 ** 7, False, None))
    for k in (1, 2):
        plans.append(('SURROGATE marks, not the note\'s records', k, 1, 2, True, None))
    plans.append(('SURROGATE marks, not the note\'s records', 2, 2, 1, True, None))
    for title, k, J, K, surr, delta in plans:
        t0 = time.time()
        cm, cc = comparison_constant(J, K)
        log(f'  [{title}] k={k} J={J} K={K}  asserted constant C={cm+cc:.3g} per tree')
        log('       n   |G-H|/n    |Z|/n   Zround/n  Zboost/n  comps/n  comps/(n log2 n)  modes')
        opts = Opts(forecast='dp', dp_cap=20, surrogate=surr)
        for n in sizes:
            w = [0.0] * 5
            modes = {}
            for shape in ('comb', 'flat', 'balanced'):
                M = big_matroid(k, n, rng, pools, shape)
                for okind in ORDERS:
                    rank = matroid_rank_order(M, okind, rng)
                    st = run_matroid(M, rank, J, K, opts, rng, n_ext=1, delta=delta)
                    nn = st['n']
                    vals = [st['mistakes'] / nn, st['z'] / nn, st['zround'] / nn,
                            st['zboost'] / nn, st['comps'] / nn]
                    w = [max(a, b) for a, b in zip(w, vals)]
                    for mname, c in st['modes'].items():
                        modes[mname] = modes.get(mname, 0) + c
            log(f'    {n:5d}  {w[0]:8.4f}  {w[1]:7.4f}  {w[2]:8.4f}  {w[3]:8.4f}  '
                f'{w[4]:7.1f}  {w[4]/math.log2(n):10.2f}        {modes}')
        log(f'       ({time.time()-t0:.0f}s)')


def suite_lemma_scaling(rng, quick, log):
    """The single-tree lemma on big stars and combs, where M is about n."""
    sizes = [64, 128, 256, 512, 1024] if not quick else [64, 128, 256, 512]
    for title, J, K, surr in (("note's delta=1/96", *note_params(1 / 96), False),
                              ('J=1, K huge', 1, 10 ** 7, False),
                              ('SURROGATE marks J=1 K=2', 1, 2, True)):
        log(f'  lemma scaling [{title}] J={J} K={K}')
        log('       n   max|Z|/n  comps/n  comps/(n log2 n)  maxM  modes')
        opts = Opts(forecast='dp', dp_cap=20, surrogate=surr)
        for n in sizes:
            z = c = 0.0
            mm = 0
            modes = {}
            for fam in ('star', 'comb', 'fatcomb', 'clusters', 'random'):
                for okind in ('random', 'along', 'against'):
                    st = lemma_case(n, fam, okind, J, K, rng, opts, choices=5)
                    z = max(z, st['zmax'] / n)
                    c = max(c, st['comps'] / n)
                    mm = max(mm, st['maxM'])
                    for mname, v in st['modes'].items():
                        modes[mname] = modes.get(mname, 0) + v
            log(f'    {n:5d}  {z:8.4f}  {c:7.1f}  {c/math.log2(n):10.2f}      {mm:5d}  {modes}')


def suite_exact_scaling(rng, pools, quick, log):
    """Exact records (dp) at fixed small J, K over a factor 16 in n.

    Only balanced shapes keep the prefix length M within reach; runs whose
    M exceeds the dp cap are skipped and counted (a zero cell with five
    skips means nothing was measured)."""
    sizes = [16, 32, 64, 128] if quick else [16, 32, 64, 128, 256]
    opts = Opts(forecast='dp', dp_cap=44 if quick else 72)
    for J, K in ((1, 2),) if quick else ((1, 2), (0, 7)):
        log(f'  exact-record scaling, balanced trees, J={J} K={K} '
            '(lemma: 3 orders x 8 hidden choices; matroid k=1,2: 5 orders)')
        log('       n  lemma: Zround/n Zboost/n comps/n maxM |'
            ' k=1: |G-H|/n |Z|/n comps/n | k=2: |G-H|/n |Z|/n comps/n  skipped')
        for n in sizes:
            t0 = time.time()
            w = [0.0, 0.0, 0.0, 0]
            skipped = 0
            for okind in ('random', 'along', 'against'):
                try:
                    st = lemma_case(n, 'balanced', okind, J, K, rng, opts, choices=8)
                except TooBig:
                    skipped += 1
                    continue
                w = [max(w[0], st['zround'] / n), max(w[1], st['zboost'] / n),
                     max(w[2], st['comps'] / n), max(w[3], st['maxM'])]
            cells = []
            for k in (1, 2):
                v = [0.0, 0.0, 0.0]
                M = big_matroid(k, n, rng, pools, 'balanced')
                for okind in ORDERS:
                    try:
                        st = run_matroid(M, matroid_rank_order(M, okind, rng),
                                         J, K, opts, rng, n_ext=1)
                    except TooBig:
                        skipped += 1
                        continue
                    v = [max(v[0], st['mistakes'] / st['n']),
                         max(v[1], st['z'] / st['n']),
                         max(v[2], st['comps'] / st['n'])]
                cells.append(v)
            log(f'    {n:5d}        {w[0]:7.3f}  {w[1]:7.3f}  {w[2]:6.1f}  {w[3]:4d} |'
                f'     {cells[0][0]:7.4f} {cells[0][1]:6.3f} {cells[0][2]:6.1f} |'
                f'     {cells[1][0]:7.4f} {cells[1][1]:6.3f} {cells[1][2]:6.1f}'
                f'   {skipped}   ({time.time()-t0:.0f}s)')


MUTANTS = {
    'round_dir': 'upper packs keep the first representative, lower the last',
    'no_discard': 'straddling packs are not charged to Z',
    'skip_exception': 'boosted misses are not charged to Z',
    'no_restart': 'records keep their masses across bands (no restart)',
    'drop_chain': 'the restart also empties the chain',
    'wrong_band': 'pack capacity uses the binary scale instead of the band',
    'heavy_only': 'only heavy slots are marked, no spill boundaries',
    'no_boost': 'a miss does not multiply any record',
    'lower_cut_upper': 'lower direction is cut at the upper cut',
    'strict_straddle': 'straddle tested with < / >= instead of <= / >',
    'no_neighbour': 'a hit is declared after one chain comparison',
}


def mutant_battery(seed, quick):
    """A fixed battery in the exact regime; returns on the first failure."""
    rng = random.Random(seed)
    opts = Opts(forecast='dp', dp_cap=26)
    mats, pools = small_matroids(rng, True, lambda s: None)
    count = 0
    for rep in range(2 if quick else 5):
        for J, K in ((0, 1), (0, 2), (1, 1), (0, 7), (2, 2)):
            for fam in FAMS:
                for okind in ('random', 'along', 'against'):
                    n = rng.choice([9, 14, 20, 28, 40])
                    try:
                        lemma_case(n, fam, okind, J, K, rng, opts, choices=8)
                        count += 1
                    except TooBig:
                        pass
            for M in mats:
                rank = matroid_rank_order(M, rng.choice(ORDERS), rng)
                run_matroid(M, rank, J, K, opts, rng, n_ext=2)
                count += 1
            for k in (2, 3):
                M = big_matroid(k, 24, rng, pools, rng.choice(['comb', 'flat', 'balanced']))
                try:
                    run_matroid(M, matroid_rank_order(M, rng.choice(ORDERS), rng),
                                J, K, opts, rng)
                    count += 1
                except TooBig:
                    pass
    # rounding at scale: all slots marked (exact), packs up to 16 labels
    for J in (0, 1, 2):
        for fam in FAMS:
            for okind in ('random', 'along', 'against'):
                lemma_case(rng.choice([150, 260, 400]), fam, okind, J, 10 ** 7,
                           rng, opts, choices=8)
                count += 1
        for k in (1, 2, 3):
            M = big_matroid(k, 200, rng, pools, rng.choice(['comb', 'flat', 'balanced']))
            run_matroid(M, matroid_rank_order(M, rng.choice(ORDERS), rng),
                        J, 10 ** 7, opts, rng)
            count += 1
    return count


def run_mutants(seed, quick, log):
    MUT.clear()
    t0 = time.time()
    count = mutant_battery(seed, quick)
    log(f'unmutated battery: {count} runs pass ({time.time()-t0:.0f}s)')
    global ONLY_FINAL
    for name, desc in MUTANTS.items():
        MUT.clear()
        MUT.add(name)
        verdicts = []
        for final in (False, True):
            ONLY_FINAL = final
            try:
                mutant_battery(seed, quick)
                verdicts.append('NOT CAUGHT')
            except AssertionError as e:
                verdicts.append('caught: ' + str(e)[:80])
            finally:
                ONLY_FINAL = False
        log(f'  {name:16s} {desc}\n      all assertions      -> {verdicts[0]}'
            f'\n      end guarantee only  -> {verdicts[1]}')
    MUT.clear()


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--quick', action='store_true')
    ap.add_argument('--mutants', action='store_true')
    ap.add_argument('--seed', type=int, default=20261226)
    ap.add_argument('--only', default='')
    args = ap.parse_args()

    def log(s):
        print(s, flush=True)

    rng = random.Random(args.seed)
    if args.mutants:
        run_mutants(args.seed, args.quick, log)
        return
    only = set(args.only.split(',')) - {''}

    def want(name):
        return not only or name in only

    t0 = time.time()
    selftest_forecast(rng, 150 if args.quick else 600)
    log(f'forecast self test: literal records == dp masses; B>=5M marks all slots '
        f'({time.time()-t0:.0f}s)')
    if want('tiny'):
        suite_tiny_lemma(rng, args.quick, log)
    if want('lemma'):
        suite_lemma(rng, args.quick, log)
    mats, pools = small_matroids(rng, args.quick, log)
    if want('small'):
        suite_small_matroids(mats, rng, args.quick, log)
    if want('mid'):
        suite_mid_matroids(rng, pools, args.quick, log)
    if want('scale'):
        suite_scaling(rng, pools, args.quick, log)
    if want('xscale'):
        suite_exact_scaling(rng, pools, args.quick, log)
    if want('lscale'):
        suite_lemma_scaling(rng, args.quick, log)
    log(f'all assertions passed ({time.time()-t0:.0f}s)')


if __name__ == '__main__':
    sys.setrecursionlimit(100000)
    main()
