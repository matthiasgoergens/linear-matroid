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

--budget runs the schedule of PRICE_BUDGET.md instead (array based, so
n ~ 10^4 to 10^5 is feasible):

  * singleton packs below L; band j >= 1 for L 4^(j-1) <= s < L 4^j with
    capacity 2^j; one-sided discards (a straddling upper pack loses only
    its labels at or below the cut, a lower pack only those above);
  * no chain on paths with top size below L; on larger paths all input
    groups smaller than L form band zero with q = 1; B = K (j+1)^2;
  * the note's finite shortcut: when the path has at most 2^B - 1 keys at
    a restart the keys of the band are inserted exactly by binary search.
    With K >= log2(n+1) this happens on every path, so there are no misses
    and the forecast records are NOT executed at these sizes.  They are
    executed (exact dp) only in the 'self' suite, n <= 56, L <= 16.

  Asserted on every run: |G-H| <= |Z|; the transitivity guarantee by an
  independent closure; per merge charge <= 2(q-1) on the claimed side;
  total rounding charge <= 32n/L; merges per band <= 6n/(L 4^(j-1)); at
  most four merges per leaf per binary scale; key counts n and 10n/q;
  prefix sums 20n/q; chain comparisons <= 222Kn; exact insertion <= B
  comparisons per key and zero miss charge; |Z| <= (32/L) k n.

  uv run python explore_tree_prices_e2e.py --budget [--quick]
        [--only self,lemma,matroid,scale,lscale] [--bn N] [--bL 64,256]
  uv run python explore_tree_prices_e2e.py --budget --mutants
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


# ======================================================================
# PRICE_BUDGET.md: shifted capacities, one-sided discards, band zero,
# forecasts skipped below L, exact chain insertion.  Everything here is
# array based (nodes are DFS intervals, not bitmasks) so that n ~ 10^4 to
# 10^5 runs in minutes.  The oracle, merge_dir, the forecast records and
# the assertion style are those of the sections above.
# ======================================================================

BUDGET_MUTANTS = {
    'two_sided': 'whole straddling pack discarded (old rule) under the one-sided charge',
    'cap_double': 'pack capacity 2^(j+1) instead of 2^j',
    'band_early': 'merges start rounding at L/4 (band boundaries off by a factor 4)',
    'wrong_side': 'upper pack discards labels above the cut, lower pack those at or below',
    'skip_band0': 'input groups smaller than L are never inserted into the chain',
    'skip_4L': 'chain skipped on paths with top size below 4L instead of L',
}
OLD_ON_BUDGET = ('round_dir', 'no_discard', 'lower_cut_upper', 'strict_straddle')


def bband(s, L):
    """0 below L, else the j >= 1 with L 4^(j-1) <= s < L 4^j."""
    return 0 if s < L else ((s // L).bit_length() - 1) // 2 + 1


def bcap(j):
    return 1 if j == 0 else 2 ** j


def merge_bill(n, L):
    """Explicit form of the note's 'O(n log L) + O(n)' sorting bill (my
    derivation): below L every leaf is in at most 4 merges per binary scale;
    a band-j merge costs fewer than 2(4 L 2^j + 2) comparisons and there are
    at most 6n/(L 4^(j-1)) of them."""
    return 4 * n * math.log2(L) + 192 * n + 32 * n / L


class LTree:
    """Rooted tree on labels 0..n-1 in array form.

    Built from child lists: kids[v] holds raw node ids (>= 0) and leaves
    coded ~label.  Empty nodes are dropped and a node with the leaf set of
    its only child is merged into it (smallest quota wins).  Internal nodes
    are renumbered in preorder (root 0) and are intervals [lo, hi) of the
    DFS leaf order; items[v] lists children in public order."""

    def __init__(self, n, kids, root=0, caps=None):
        check(n >= 2, 'need at least two labels')
        N0 = len(kids)
        if caps is None:
            caps = [None] * N0
        pre, stack = [], [root]
        while stack:
            v = stack.pop()
            pre.append(v)
            for c in kids[v]:
                if c >= 0:
                    stack.append(c)
        rsize = [0] * N0
        for v in reversed(pre):
            s = 0
            for c in kids[v]:
                s += rsize[c] if c >= 0 else 1
            rsize[v] = s
        check(rsize[root] == n, 'tree does not cover the labels')
        self.n = n
        self.par, self.size, self.lo, self.hi = [], [], [], []
        self.cap, self.items = [], []
        self.order, self.lpar, self.lcap = [], [-1] * n, {}
        stack = [(root, -1)]
        while stack:
            item, p = stack.pop()
            if p == -2:
                self.hi[item] = len(self.order)
                continue
            cap, live = None, None
            while item >= 0:
                c0 = caps[item]
                if c0 is not None and (cap is None or c0 < cap):
                    cap = c0
                live = [c for c in kids[item] if c < 0 or rsize[c]]
                if len(live) != 1:
                    break
                item = live[0]
            if item < 0:
                x = ~item
                check(self.lpar[x] == -1 and p >= 0, 'label attached twice')
                self.lpar[x] = p
                if cap is not None:
                    self.lcap[x] = cap
                self.order.append(x)
                self.items[p].append(item)
                continue
            v = len(self.par)
            self.par.append(p)
            self.size.append(rsize[item])
            self.lo.append(len(self.order))
            self.hi.append(0)
            self.cap.append(cap)
            self.items.append([])
            if p >= 0:
                self.items[p].append(v)
            stack.append((v, -2))
            for c in reversed(live):
                stack.append((c, v))
        check(len(self.order) == n, 'tree does not cover the labels')
        self.N = N = len(self.par)
        self.pos = [0] * n
        for i, x in enumerate(self.order):
            self.pos[x] = i
        self.scale = [s.bit_length() - 1 for s in self.size]
        for v in range(N):
            check(len(self.items[v]) >= 2 and
                  self.hi[v] - self.lo[v] == self.size[v], 'unary node')
        self.tops = sorted(
            (v for v in range(N) if self.par[v] < 0 or
             self.scale[self.par[v]] != self.scale[v]),
            key=lambda v: (self.size[v], v))

    def depth(self):
        d, best = [0] * self.N, 0
        for v in range(1, self.N):
            d[v] = d[self.par[v]] + 1
            best = max(best, d[v])
        return best + 1


def ltree_from_tree(tree, capmap=None):
    """The bitmask Tree of the sections above in array form."""
    capmap = capmap or {}
    kids = [[] for _ in tree.mask]
    caps = [capmap.get(m) for m in tree.mask]
    for v, m in enumerate(tree.mask):
        if tree.size[v] == 1:
            kids[v].append(~(m.bit_length() - 1))
        else:
            kids[v].extend(tree.children[v])
    return LTree(tree.n, kids, 0, caps)


LSHAPES = ['star', 'comb', 'fatcomb', 'teeth', 'balanced', 'random', 'clusters']


def lfam_kids(shape, n, rng, L=64):
    """The families of FAMS as child lists (same shapes, any n), plus
    'teeth': a comb whose teeth are stars of size about L."""
    p = list(range(n))
    rng.shuffle(p)
    if shape == 'star':
        return [[~x for x in p]], 0
    if shape == 'comb':
        kids = [None] * (n - 1)
        for m in range(2, n + 1):            # the prefix of length m is node n-m
            kids[n - m] = [n - m + 1 if m > 2 else ~p[0], ~p[m - 1]]
        return kids, 0
    if shape in ('fatcomb', 'teeth'):
        kids, prev, i = [], -1, 0
        while i < n:
            t = rng.randint(1, 5) if shape == 'fatcomb' else \
                rng.randint(max(1, L // 4), 2 * L)
            kids.append([~x for x in p[i:i + t]])
            kids.append(([prev] if prev >= 0 else []) + [len(kids) - 1])
            prev = len(kids) - 1
            i += t
        return kids, prev
    if shape == 'clusters':
        t = max(2, int(round(n ** 0.5)))
        kids = [[]]
        for i in range(0, n, t):
            kids.append([~x for x in p[i:i + t]])
            kids[0].append(len(kids) - 1)
        return kids, 0
    if shape in ('balanced', 'random'):
        kids, stack = [[]], [(0, 0, n)]
        while stack:
            v, lo, hi = stack.pop()
            if shape == 'balanced':
                cuts = [(lo + hi) // 2]
            else:
                parts = rng.randint(2, min(5, hi - lo))
                cuts = sorted(rng.sample(range(lo + 1, hi), parts - 1))
            for a, b in zip([lo] + cuts, cuts + [hi]):
                if b - a == 1:
                    kids[v].append(~p[a])
                else:
                    kids.append([])
                    kids[v].append(len(kids) - 1)
                    stack.append((len(kids) - 1, a, b))
        return kids, 0
    raise ValueError(shape)


def ltree(shape, n, rng, L=64):
    kids, root = lfam_kids(shape, n, rng, L)
    return LTree(n, kids, root)


LORDERS = ['random', 'along', 'against', 'riffle']


def lorder_rank(tree, kind, rng):
    n, dfs = tree.n, tree.order
    if kind == 'random':
        order = list(range(n))
        rng.shuffle(order)
    elif kind == 'along':
        order = list(dfs)
    elif kind == 'against':
        order = dfs[::-1]
    elif kind == 'riffle':                 # the two halves of the DFS order interleaved
        h = (n + 1) // 2
        order = [None] * n
        order[0::2] = dfs[:h]
        order[1::2] = dfs[h:]
    else:
        raise ValueError(kind)
    rank = [0] * n
    for i, x in enumerate(order):
        rank[x] = i
    return rank


def lgreedy(n, systems, order):
    """Greedy basis of the quota matroid; systems = [(tree, caps, leafcaps)].

    A full quota kills its whole DFS interval, so rejections cost O(1) and
    only accepted labels walk to the root."""
    inG = bytearray(n)
    cnts = [[0] * tr.N for tr, _, _ in systems]
    dead = [bytearray(n) for _ in systems]
    for t, (tr, caps, lcap) in enumerate(systems):
        for v in range(tr.N):
            if caps[v] == 0:
                dead[t][tr.lo[v]:tr.hi[v]] = b'\x01' * tr.size[v]
        for x, c in lcap.items():
            if c == 0:
                dead[t][tr.pos[x]] = 1
    walk = [(tr.pos, tr.lpar, tr.par, caps, cnts[t], dead[t], tr.lo, tr.hi)
            for t, (tr, caps, _) in enumerate(systems)]
    for x in order:
        for w in walk:
            if w[5][w[0][x]]:
                break
        else:
            inG[x] = 1
            for pos, lpar, par, caps, cnt, dd, lo, hi in walk:
                v = lpar[x]
                while v >= 0:
                    c = cnt[v] + 1
                    cnt[v] = c
                    if c == caps[v]:
                        dd[lo[v]:hi[v]] = b'\x01' * (hi[v] - lo[v])
                    v = par[v]
    return inG, cnts


def lprices(tree, rank, inW, marked):
    """price[v] = dearest winner under v (-1 if none); fm[v] = first marked
    ancestor of v including v (-1 if none)."""
    N, items, par = tree.N, tree.items, tree.par
    price = [-1] * N
    for v in range(N - 1, -1, -1):
        m = -1
        for c in items[v]:
            if c >= 0:
                pc = price[c]
            else:
                pc = rank[~c] if inW[~c] else -1
            if pc > m:
                m = pc
        price[v] = m
    fm = [-1] * N
    for v in range(N):
        fm[v] = v if marked[v] else (fm[par[v]] if par[v] >= 0 else -1)
    return price, fm


class BOpts:
    def __init__(self, exact=True, dp_cap=24, leafcount=True, circ_cap=1500):
        self.exact = exact            # the note's finite shortcut where allowed
        self.dp_cap = dp_cap          # forecast records by exact DP up to this M
        self.leafcount = leafcount    # count merges per leaf per binary scale
        self.circ_cap = circ_cap      # explicit fundamental circuits up to this n


def run_budget(tree, oracle, L, K, opts):
    """Comparison procedure with the PRICE_BUDGET schedule.

    The algorithm sees the weights only through oracle.less; oracle.rank is
    read by the choice-independent audits (icheck) and nowhere else."""
    n = tree.n
    check(L >= 4 and L & (L - 1) == 0, 'L must be a power of two, at least 4')
    Lrun = max(2, L // 4) if 'band_early' in MUT else L
    Lskip = 4 * L if 'skip_4L' in MUT else L
    size, scale, items, pos = tree.size, tree.scale, tree.items, tree.pos
    rank, less = oracle.rank, oracle.less
    T = dict(L=L, K=K, paths=[], bmerge={}, smerge={}, swork={}, keys={},
             inputs={}, sumM={}, modes={}, merge_comps=0, chain_comps=0,
             maxM=0, maxins=0, leafmax=0, nbig=0, allexact=True)
    summ = {}
    leafc = {} if opts.leafcount else None

    def bump(d, j, v):
        d[j] = d.get(j, 0) + v

    for top in tree.tops:
        nodes, u, sc = [], top, scale[top]
        while True:
            nodes.append(u)
            same = [c for c in items[u] if c >= 0 and scale[c] == sc]
            icheck(len(same) <= 1, 'two children of the parent scale')
            if not same:
                break
            u = same[0]
        nodes.reverse()                                   # bottom to top
        onpath = set(nodes)
        groups, sums, keyl = [], [], []
        for pi, u in enumerate(nodes):
            for c in items[u]:
                if c >= 0:
                    if c in onpath:
                        continue
                    sm = summ.pop(c)
                    s = size[c]
                    g = dict(pos=pi, attach=u, size=s, band=bband(s, L),
                             lo=tree.lo[c], hi=tree.hi[c], node=c, up=None, dn=None)
                    if sm[0] == 's':
                        keys = sm[1]
                    else:
                        g['up'], g['dn'] = sm[1], sm[2]
                        keys = list(dict.fromkeys([p[0] for p in sm[1]] +
                                                  [p[0] for p in sm[2]]))
                        qg = bcap(g['band'])
                        icheck(max(len(sm[1]), len(sm[2])) <= 2 * s // qg + 1,
                               'more than 2s/q+1 packs in a group summary')
                        icheck(len(keys) * qg <= 4 * s + 2 * qg,
                               'an input supplies more than 4s/q+2 keys')
                        icheck(len(keys) * qg <= 5 * s,
                               'an input supplies more than 5s/q keys')
                else:
                    x = ~c
                    g = dict(pos=pi, attach=u, size=1, band=0, lo=pos[x],
                             hi=pos[x] + 1, node=-1, up=None, dn=None)
                    sm = ('s', [x])
                    keys = sm[1]
                g['nkeys'] = len(keys)
                groups.append(g)
                sums.append(sm)
                keyl.append(keys)
        icheck(sum(g['size'] for g in groups) == size[top],
               'groups do not partition the leaves under the path top')
        chained = size[top] >= Lskip
        chain, misses, runs = [], [], []
        if chained:
            # ---- chain phase; skipped on paths with top size below L
            before = oracle.count
            for g in groups:
                bump(T['inputs'], g['band'], g['size'])
                bump(T['keys'], g['band'], g['nkeys'])
            for j in sorted({g['band'] for g in groups}, reverse=True):
                if j == 0 and 'skip_band0' in MUT:
                    continue
                M = sum(g['nkeys'] for g in groups if g['band'] >= j)
                B = K * (j + 1) ** 2
                bump(T['sumM'], j, M)
                T['maxM'] = max(T['maxM'], M)
                run = dict(band=j, M=M, B=B, mode=None)
                ridx = len(runs)
                runs.append(run)
                if opts.exact and (B >= 64 or M <= (1 << B) - 1):
                    # "If the path has at most 2^B-1 keys at a restart,
                    # simply insert the current keys exactly by binary search."
                    run['mode'] = 'exact'
                    worst = 0
                    for gi, g in enumerate(groups):
                        if g['band'] != j:
                            continue
                        for x in keyl[gi]:
                            c0 = oracle.count
                            a, b = 0, len(chain)
                            while a < b:
                                mid = (a + b) >> 1
                                if less(x, chain[mid]):
                                    b = mid
                                else:
                                    a = mid + 1
                            if oracle.count - c0 > worst:
                                worst = oracle.count - c0
                            chain.insert(a, x)
                    icheck(worst <= B, 'exact insertion used more than B comparisons')
                    T['maxins'] = max(T['maxins'], worst)
                else:
                    if M > opts.dp_cap:
                        raise TooBig(M)
                    run['mode'] = 'dp'
                    T['allexact'] = False
                    F = 1 << B
                    aidx, a = {}, 0
                    for gi, g in enumerate(groups):
                        if g['band'] >= j:
                            for x in keyl[gi]:
                                aidx[x] = a
                                a += 1
                    rec = DPRecords(M, len(chain), F)
                    expect = start = None
                    nk = 0
                    for gi, g in enumerate(groups):
                        if g['band'] != j:
                            continue
                        for x in keyl[gi]:
                            nk += 1
                            mass = rec.masses(aidx[x])
                            total = sum(mass)
                            icheck(total > 0, 'no record left')
                            if start is None:
                                start = total
                                icheck(total <= 2 ** (5 * M),
                                       'more than 2^(5M) records at a restart')
                            if expect is not None:
                                icheck(total == expect,
                                       'total mass after a miss is inconsistent')
                            marks = spill_marks(mass, total, F)
                            icheck(len(marks) < F, 'F or more marked slots')
                            c0 = oracle.count
                            res = slot_search(x, chain, marks, oracle)
                            icheck(oracle.count - c0 <= 2 * B,
                                   'more than 2B comparisons for a key')
                            expect = None
                            if res[0]:
                                chain.insert(res[1], x)
                                rec.hit(res[1])
                            else:
                                _, lo, hi = res
                                misses.append((x, gi, ridx, lo, hi, tuple(chain)))
                                inner = sum(mass[lo + 1:hi])
                                icheck((F - 1) * inner <= total,
                                       'a miss more than doubles the total mass')
                                rec.miss(aidx[x], lo, hi)
                                expect = total + (F - 1) * inner
                    final = rec.total()
                    icheck(final <= 2 ** (6 * M), 'final mass exceeds 2^(6M)')
                    icheck(final <= start * 2 ** nk,
                           'mass grew faster than doubling per arrival')
                bump(T['modes'], run['mode'], 1)
            T['chain_comps'] += oracle.count - before

        # ---- merge phase: smallest two current sizes first, ties by serial
        before = oracle.count
        ng = len(groups)
        heap = [(g['size'], i) for i, g in enumerate(groups)]
        heapify(heap)
        cur = dict(enumerate(sums))
        merges, nbig = [], 0
        while len(heap) > 1:
            s1, r1 = heappop(heap)
            s2, r2 = heappop(heap)
            s = s1 + s2
            A, Bs = cur.pop(r1), cur.pop(r2)
            ser = ng + len(merges)
            ja = bband(s, L)                 # the note's band (audit)
            jr = bband(s, Lrun)              # the band the run uses
            bsc = s.bit_length() - 1
            bump(T['smerge'], bsc, 1)
            bump(T['swork'], bsc, s)
            if ja:
                bump(T['bmerge'], ja, 1)
            rec = None
            if jr == 0:
                a, b = A[1], Bs[1]
                out, i, k2, la, lb = [], 0, 0, len(a), len(b)
                while i < la and k2 < lb:
                    if less(a[i], b[k2]):
                        out.append(a[i])
                        i += 1
                    else:
                        out.append(b[k2])
                        k2 += 1
                out.extend(a[i:])
                out.extend(b[k2:])
                res = ('s', out)
                members = out
            else:
                q = 2 ** (jr + 1 if 'cap_double' in MUT else jr)
                pa = ([(x, (x,)) for x in A[1]],) * 2 if A[0] == 's' else A[1:]
                pb = ([(x, (x,)) for x in Bs[1]],) * 2 if Bs[0] == 's' else Bs[1:]
                up = merge_dir(pa[0], pb[0], q, True, oracle)
                dn = merge_dir(pa[1], pb[1], q, False, oracle)
                qa = bcap(ja)
                if not ONLY_FINAL:
                    for upper, packs in ((True, up), (False, dn)):
                        check(len(packs) <= 2 * s // qa + 1, 'more than 2s/q+1 packs')
                        tot, last = 0, -1
                        for rep, mem, reps in packs:
                            check(len(mem) <= qa, 'pack above capacity')
                            tot += len(mem)
                            rr = rank[rep]
                            if upper:
                                check(all(rank[x] <= rr for x in mem) and
                                      rr == rank[reps[-1]],
                                      'upper representative is not the pack maximum')
                            else:
                                check(all(rank[x] >= rr for x in mem) and
                                      rr == rank[reps[0]],
                                      'lower representative is not the pack minimum')
                            check(last < rank[reps[0]] and
                                  all(rank[reps[i]] < rank[reps[i + 1]]
                                      for i in range(len(reps) - 1)),
                                  'representatives out of order')
                            last = rank[reps[-1]]
                        check(tot == s, 'packs do not partition the merge')
                rec = dict(size=s, band=ja,
                           up=[(p[0], p[1], p[2][0], p[2][-1]) for p in up],
                           dn=[(p[0], p[1], p[2][0], p[2][-1]) for p in dn])
                res = ('p', [(p[0], p[1]) for p in up], [(p[0], p[1]) for p in dn])
                members = [x for p in up for x in p[1]]
                nbig += 1
            if leafc is not None:
                arr = leafc.get(bsc)
                if arr is None:
                    arr = leafc[bsc] = [0] * n
                for x in members:
                    arr[x] += 1
            merges.append((r1, r2, rec))
            cur[ser] = res
            heappush(heap, (s, ser))
        final = cur[heap[0][1]]
        if final[0] == 's':
            icheck(all(rank[final[1][i]] < rank[final[1][i + 1]]
                       for i in range(len(final[1]) - 1)),
                   'singleton summary is not sorted')
        summ[top] = final
        T['merge_comps'] += oracle.count - before
        T['nbig'] += nbig
        T['paths'].append(dict(top=top, nodes=nodes, groups=groups, chain=chain,
                               misses=misses, runs=runs, merges=merges,
                               nbig=nbig, chained=chained))

    # ---- choice-independent claims of PRICE_BUDGET.md
    if leafc:
        T['leafmax'] = max(max(arr) for arr in leafc.values())
        icheck(T['leafmax'] <= 4,
               'a leaf is in more than four merges at one binary scale')
    for b, v in T['swork'].items():
        icheck(v <= 4 * n, f'merge sizes at binary scale {b} exceed 4n')
    for j, v in T['bmerge'].items():
        icheck(v * L * 4 ** (j - 1) <= 6 * n,
               f'more than 6n/(L 4^(j-1)) merges in band {j}')
    for j, v in T['inputs'].items():
        icheck(v <= (2 * n if j else n), f'input groups of band {j} too large')
    for j, v in T['keys'].items():
        icheck(v * bcap(j) <= (10 * n if j else n),
               f'band {j} supplies more than 10n/q keys (n in band zero)')
    for j, v in T['sumM'].items():
        icheck(v * bcap(j) <= 20 * n, f'prefix lengths of band {j} exceed 20n/q')
    icheck(T['merge_comps'] <= merge_bill(n, L), 'merge comparisons above the bill')
    check(T['chain_comps'] <= 222 * K * n, 'chain comparisons exceed 222Kn')
    return T


def account_budget(tree, T, oracle, rank, inW, marked, des, pf=None):
    """The proof's bookkeeping for one hidden choice, PRICE_BUDGET rules:
    one-sided discards at straddling packs, whole packs of boosted misses."""
    n, L, K = tree.n, T['L'], T['K']
    INF = n
    size, order = tree.size, tree.order
    price, fm = pf or lprices(tree, rank, inW, marked)
    S = [-1] * n
    for y in des:
        f = fm[tree.lpar[y]]
        check(not inW[y] and f >= 0 and price[f] < rank[y],
              'designation is not admissible')
        S[y] = f
    inZ, isE = bytearray(n), bytearray(n)
    arep, drep, home = list(range(n)), list(range(n)), [0] * n
    zround = zboost = rcharge = pairs = nstraddle = 0
    ratio = 0.0
    bcharge = {}
    two, wrong = 'two_sided' in MUT, 'wrong_side' in MUT
    strict = 'strict_straddle' in MUT

    for P in T['paths']:
        if not P['chained'] and not P['nbig']:
            continue          # all singletons: the sorted output certifies
        top, groups = P['top'], P['groups']
        labels = order[tree.lo[top]:tree.hi[top]]
        if P['chained']:
            gp = []
            for g in groups:
                f = fm[g['attach']]
                gp.append(price[f] if f >= 0 else INF)
            icheck(all(gp[i] <= gp[i + 1] for i in range(len(gp) - 1)),
                   'group prices not monotone in attachment order')
            link = {}
            boosts = [0] * len(P['runs'])
            for x, gi, ridx, lo, hi, snap in P['misses']:
                p = gp[gi]
                h = sum(1 for c in snap if rank[c] <= p)
                if lo < h < hi:
                    boosts[ridx] += 1
                    link[x] = None
                    g = groups[gi]
                    if g['up'] is None:
                        charged = [(x,)]
                    else:
                        charged = [mem for d in (g['up'], g['dn'])
                                   for rep, mem in d if rep == x]
                    for mem in charged:
                        icheck(len(mem) <= bcap(g['band']),
                               'charged pack above capacity')
                        for z in mem:
                            if not inZ[z]:
                                inZ[z] = 1
                                zboost += 1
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
                if r['mode'] == 'dp':
                    icheck(b * r['B'] <= 6 * r['M'],
                           'truthful record boosted more than 6M/B times')
                else:
                    check(b == 0, 'miss charge under exact insertion')
            chain = P['chain']
            icheck(all(rank[chain[i]] < rank[chain[i + 1]]
                       for i in range(len(chain) - 1)), 'chain is not sorted')
            icheck(all(oracle.knows(chain[i], chain[i + 1])
                       for i in range(len(chain) - 1)), 'chain is not certified')
            if not ONLY_FINAL:
                cpos = {x: i for i, x in enumerate(chain)}
                for gi, g in enumerate(groups):
                    if g['up'] is None:
                        for x in order[g['lo']:g['hi']]:
                            arep[x] = drep[x] = x
                            home[x] = gi
                    else:
                        for rep, mem in g['up']:
                            for x in mem:
                                arep[x] = rep
                                home[x] = gi
                        for rep, mem in g['dn']:
                            for x in mem:
                                drep[x] = rep
                nn = len(P['nodes'])
                best, wc = [-1] * nn, [0] * nn
                for b in labels:
                    if inW[b] and not inZ[b]:
                        gi, a = home[b], arep[b]
                        check(rank[b] <= rank[a] <= gp[gi],
                              'b <= a <= price(U) fails')
                        la = link.get(a, a)
                        check(la is not None, 'upper key has no link')
                        check(la in cpos, 'upper link is not in the chain')
                        check(rank[a] <= rank[la] <= gp[gi], 'upper link above price')
                        pi = groups[gi]['pos']
                        if cpos[la] > best[pi]:
                            best[pi] = cpos[la]
                        wc[pi] += 1
                for i in range(1, nn):
                    if best[i - 1] > best[i]:
                        best[i] = best[i - 1]
                    wc[i] += wc[i - 1]
                posn = {u: i for i, u in enumerate(P['nodes'])}
                for y in labels:
                    u = S[y]
                    if u < 0 or inZ[y]:
                        continue
                    pi = posn.get(u)
                    if pi is None:
                        continue
                    d = drep[y]
                    check(gp[home[y]] == price[u] < rank[d] <= rank[y],
                          'price(V) < d <= y fails')
                    ld = link.get(d, d)
                    check(ld is not None, 'lower key has no link')
                    check(ld in cpos, 'lower link is not in the chain')
                    check(price[u] < rank[ld] <= rank[d], 'lower link below price')
                    check(best[pi] < cpos[ld], 'links out of order in the chain')
                    pairs += wc[pi]

        if not P['nbig']:
            continue
        st = size[top]
        E = [y for y in labels if S[y] >= 0 and size[S[y]] > st]
        icheck(len({S[y] for y in E}) <= 1, 'exported outsiders disagree on mark')
        lowcut = price[S[E[0]]] if E else None
        for y in E:
            isE[y] = 1
        mw = []
        for g in groups:
            if g['node'] >= 0:
                mw.append(price[g['node']])
            else:
                x = order[g['lo']]
                mw.append(rank[x] if inW[x] else -1)
        for r1, r2, rec in P['merges']:
            m = mw[r1] if mw[r1] > mw[r2] else mw[r2]
            mw.append(m)
            if rec is None:
                continue
            q = bcap(rec['band'])
            charge = 0
            for upper in (True, False):
                packs = rec['up'] if upper else rec['dn']
                cut = m if (upper or 'lower_cut_upper' in MUT) else lowcut
                if cut is None:
                    continue
                if strict:
                    bad = [pk for pk in packs if rank[pk[2]] < cut <= rank[pk[3]]]
                else:
                    bad = [pk for pk in packs if rank[pk[2]] <= cut < rank[pk[3]]]
                icheck(len(bad) <= 1, 'two straddling packs in one merge')
                if bad and 'no_discard' not in MUT:
                    icheck(q > 1, 'a pack straddles at capacity one')
                    nstraddle += 1
                    rep, mem = bad[0][0], bad[0][1]
                    if two:
                        side = mem
                    elif upper != wrong:
                        side = [z for z in mem if rank[z] <= cut]
                    else:
                        side = [z for z in mem if rank[z] > cut]
                    if upper:
                        icheck(rank[rep] > cut and all(rank[z] <= cut for z in side),
                               'upper pack discards a label above the cut')
                    else:
                        icheck(rank[rep] <= cut and all(rank[z] > cut for z in side),
                               'lower pack discards a label at or below the cut')
                    icheck(len(side) <= q - 1,
                           'one direction discards more than q-1 labels')
                    charge += len(side)
                    for z in side:
                        if not inZ[z]:
                            inZ[z] = 1
                            zround += 1
                if ONLY_FINAL:
                    continue
                if upper:
                    for rep, mem, _, _ in packs:
                        if rank[rep] > cut:
                            for b in mem:
                                if inW[b] and not inZ[b]:
                                    check(False, 'surviving winner above the upper cut')
                else:
                    for rep, mem, _, _ in packs:
                        if rank[rep] <= cut:
                            for y in mem:
                                if isE[y] and not inZ[y]:
                                    check(False, 'surviving outsider at or '
                                                 'below the lower cut')
            icheck(charge <= 2 * (q - 1), 'a merge is charged more than 2(q-1)')
            rcharge += charge
            bcharge[rec['band']] = bcharge.get(rec['band'], 0) + charge
            if q > 1 and charge > ratio * 2 * (q - 1):
                ratio = charge / (2 * (q - 1))
        for y in E:
            isE[y] = 0

    z = sum(inZ)
    icheck(z == zround + zboost, 'Z miscounted')
    icheck(rcharge * L <= 32 * n, 'rounding charge exceeds 32n/L')
    for j, c in bcharge.items():
        icheck(c * L * 4 ** (j - 1) <= 12 * n * (2 ** j - 1),
               f'rounding charge of band {j} exceeds its share')
    icheck(zboost * K <= 480 * n, 'boost charge exceeds 480n/K')
    if T['allexact']:
        check(zboost == 0, 'miss charge under exact insertion')
        check(z * L <= 32 * n, '|Z| exceeds 32n/L')
    else:
        check(z * L * K <= 32 * n * K + 480 * n * L, '|Z| exceeds 32n/L + 480n/K')
    return dict(Z=inZ, z=z, zround=zround, zboost=zboost, rcharge=rcharge,
                pairs=pairs, nstraddle=nstraddle, S=S, des=des, ratio=ratio)


def budget_guarantee(tree, rank, oracle, jobs, chunk=1 << 14):
    """b < y follows by transitivity from the recorded comparisons for every
    designated y outside Z and every winner b in S(y) outside Z.

    Independent of the bookkeeping: a transitive closure over bitsets indexed
    by DFS position, a chunk of positions at a time to bound memory."""
    n, order, tlo, thi = tree.n, tree.order, tree.lo, tree.hi
    preds = [[] for _ in range(n)]
    for lo, hi in oracle.edges():
        check(rank[lo] < rank[hi], 'oracle edge against the true order')
        preds[hi].append(lo)
    byrank = sorted(range(n), key=rank.__getitem__)
    ncheck = 0
    for c0 in range(0, n, chunk):
        c1 = min(n, c0 + chunk)
        bit = [0] * n
        for p in range(c0, c1):
            bit[order[p]] = 1 << (p - c0)
        upto = [0] * n                    # labels certified <= v, in this chunk
        for v in byrank:
            acc = bit[v]
            for u in preds[v]:
                acc |= upto[u]
            upto[v] = acc
        for inW, acc in jobs:
            Z, S = acc['Z'], acc['S']
            wz = 0
            for p in range(c0, c1):
                x = order[p]
                if inW[x] and not Z[x]:
                    wz |= bit[x]
            for y in acc['des']:
                if Z[y]:
                    continue
                f = S[y]
                a, b = max(tlo[f], c0), min(thi[f], c1)
                if a < b:
                    miss = ((wz & ~upto[y]) >> (a - c0)) & ((1 << (b - a)) - 1)
                    check(miss == 0, lambda: 'pair not certified: y=%d b=%d' % (
                        y, order[a + (miss & -miss).bit_length() - 1]))
                    ncheck += 1
    return ncheck


def lhidden(tree, rank, rng, count):
    """Winner sets, marks and designations in the styles of hidden_choices."""
    n, N = tree.n, tree.N
    out = []
    for c in range(count):
        style = c % 5
        pm = rng.choice([.15, .4, .8])
        marked = bytearray(1 if rng.random() < pm else 0 for _ in range(N))
        if rng.random() < .7:
            marked[0] = 1
        if style == 0:      # biased to cheap labels
            inW = bytearray(1 if rng.random() < .7 * (1 - rank[x] / n) ** 3 else 0
                            for x in range(n))
        elif style == 1:    # threshold: winners first
            th = rng.randint(0, n)
            inW = bytearray(1 if rank[x] < th else 0 for x in range(n))
        elif style == 2:    # uniform
            inW = bytearray(1 if rng.random() < .5 else 0 for _ in range(n))
        elif style == 3:    # winners are the dearest labels
            th = rng.randint(0, n)
            inW = bytearray(1 if rank[x] >= th else 0 for x in range(n))
        else:               # greedy of a random laminar matroid, tight marks
            caps = [rng.randint(0, tree.size[v]) for v in range(N)]
            inW, cnts = lgreedy(n, [(tree, caps, {})],
                                sorted(range(n), key=rank.__getitem__))
            marked = bytearray(1 if cnts[0][v] == caps[v] else 0 for v in range(N))
        out.append((inW, marked, rng.choice([1.0, 1.0, .5])))
    return out


def budget_lemma_case(tree, rank, L, K, opts, rng, choices=4):
    """The tree lemma alone under the PRICE_BUDGET schedule."""
    n = tree.n
    oracle = Oracle(rank)
    T = run_budget(tree, oracle, L, K, opts)
    st = dict(n=n, comps=oracle.count, mc=T['merge_comps'], cc=T['chain_comps'],
              z=0, zround=0, zboost=0, rcharge=0, ratio=0.0, pairs=0,
              straddles=0, choices=0, T=T)
    jobs = []
    for inW, marked, frac in lhidden(tree, rank, rng, choices):
        pf = lprices(tree, rank, inW, marked)
        price, fm = pf
        des = []
        for y in range(n):
            if not inW[y]:
                f = fm[tree.lpar[y]]
                if f >= 0 and price[f] < rank[y] and (frac >= 1 or rng.random() < frac):
                    des.append(y)
        acc = account_budget(tree, T, oracle, rank, inW, marked, des, pf)
        jobs.append((inW, acc))
        for key in ('z', 'zround', 'zboost', 'rcharge', 'ratio'):
            st[key] = max(st[key], acc[key])
        st['pairs'] += acc['pairs']
        st['straddles'] += acc['nstraddle']
        st['choices'] += 1
    st['certified'] = budget_guarantee(tree, rank, oracle, jobs)
    return st


class LMatroid:
    """k laminar quota systems in array form; tree.cap holds the quotas."""

    def __init__(self, n, trees, name='', how=''):
        self.n, self.k, self.trees = n, len(trees), trees
        self.name, self.how = name, how

    def greedy(self, order):
        return lgreedy(self.n, [(t, t.cap, t.lcap) for t in self.trees], order)

    def to_quota(self):
        systems = []
        for t in self.trees:
            d = {sum(1 << x for x in t.order[t.lo[v]:t.hi[v]]): t.cap[v]
                 for v in range(t.N) if t.cap[v] is not None}
            d.update({1 << x: c for x, c in t.lcap.items()})
            systems.append(d)
        return QuotaMatroid(self.n, systems, self.name, self.how)


def lmat_from_quota(M):
    return LMatroid(M.n, [ltree_from_tree(tr, M.systems[t])
                          for t, tr in enumerate(M.trees())], M.name, M.how)


def lbig_matroid(k, n, rng, pools, shape):
    """big_matroid/compose in array form: the same blocks, the same shapes
    and the same truncation rule, built without bitmasks of n bits."""
    if k == 1:
        tr = ltree({'comb': 'comb', 'flat': 'clusters'}.get(shape, shape), n, rng)
        tr.cap = [max(1, min(c, int(c * rng.uniform(.3, .8)) + rng.randint(0, 1)))
                  for c in tr.size]
        return LMatroid(n, [tr], f'laminar-{shape}', 'laminar matroid (closed form)')
    blocks, total = [], 0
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
    kids = [[] for _ in range(k)]
    caps = [[] for _ in range(k)]

    def new(t, its, cap):
        kids[t].append(its)
        caps[t].append(cap)
        return len(kids[t]) - 1

    def place(blk, off):
        m, systems, _ = blk
        pend = []
        for t, d in enumerate(pad(systems, k, rng)):
            tops, loose = [], (1 << m) - 1
            for s, cap in sorted(d.items(), key=lambda kv: (kv[0].bit_count(), kv[0])):
                inside = [(ms, it) for ms, it in tops if ms & s]
                check(all(ms & ~s == 0 for ms, _ in inside), 'block is not laminar')
                its = [it for _, it in inside] + [~(off + x) for x in bits(s & loose)]
                loose &= ~s
                tops = [e for e in tops if not e[0] & s] + [(s, new(t, its, cap))]
            pend.append([it for _, it in tops] + [~(off + x) for x in bits(loose)])
        return pend

    def trunc(pend, r, lo):
        cap = rng.randint(max(lo, r - 3), r) if r > lo else r
        which = [t for t in range(k) if rng.random() < .6] or [rng.randrange(k)]
        for t in which:
            pend[t] = [new(t, pend[t], cap)]
        return cap

    off = 0
    if shape == 'balanced':
        def rec(a, b):
            nonlocal off
            if b - a == 1:
                pb = place(blocks[a], off)
                off += blocks[a][0]
                return pb, blocks[a][2], blocks[a][2]
            h = (a + b) // 2
            p1, r1, b1 = rec(a, h)
            p2, r2, b2 = rec(h, b)
            pend, r, big = [x + y for x, y in zip(p1, p2)], r1 + r2, max(b1, b2)
            if rng.random() < .8:
                r = trunc(pend, r, max(3, big))
            return pend, r, big
        pend = rec(0, len(blocks))[0]
    else:
        pend, r, big = [[] for _ in range(k)], 0, 0
        for i, blk in enumerate(blocks):
            for t, pb in enumerate(place(blk, off)):
                pend[t].extend(pb)
            off += blk[0]
            r += blk[2]
            big = max(big, blk[2])
            if i and (shape == 'comb' or i == len(blocks) - 1):
                r = trunc(pend, r, max(3, big))
    trees = [LTree(off, kids[t], new(t, pend[t], None), caps[t]) for t in range(k)]
    return LMatroid(off, trees, f'compose-{shape}',
                    'direct sums and truncations of verified blocks')


def lmat_order(M, kind, rng):
    n = M.n
    if kind == 'random':
        order = list(range(n))
        rng.shuffle(order)
    elif kind == 'along':
        order = list(M.trees[0].order)
    elif kind == 'against':
        order = M.trees[0].order[::-1]
    else:
        p = list(range(n))
        rng.shuffle(p)
        B, _ = M.greedy(p)
        ins = [x for x in p if B[x]]
        outs = [x for x in p if not B[x]]
        order = ins + outs if kind == 'winners' else outs + ins
    rank = [0] * n
    for i, x in enumerate(order):
        rank[x] = i
    return rank


def run_matroid_budget(M, rank, L, K, opts, rng, n_ext=2):
    """Whole predictor on one weighted matroid with the PRICE_BUDGET lemma."""
    n, k = M.n, M.k
    order = sorted(range(n), key=rank.__getitem__)
    inG, cnts = M.greedy(order)
    r = sum(inG)
    markeds, pfs = [], []
    for t, tr in enumerate(M.trees):
        marked = bytearray(1 if tr.cap[v] is not None and cnts[t][v] == tr.cap[v]
                           else 0 for v in range(tr.N))
        markeds.append(marked)
        pfs.append(lprices(tr, rank, inG, marked))
    des = [[] for _ in range(k)]
    explicit = n <= opts.circ_cap
    quota = {}
    for y in range(n):
        if inG[y]:
            continue
        if any(tr.lcap.get(y) == 0 for tr in M.trees):
            continue                            # loop: empty circuit
        best, have = None, []
        for t, tr in enumerate(M.trees):
            f = pfs[t][1][tr.lpar[y]]           # smallest tight quota around y
            if f >= 0:
                have.append((t, f))
                if best is None or cnts[t][f] < best[0]:
                    best = (cnts[t][f], t, f)
        check(best is not None, 'outsider with no tight quota: G is not a basis')
        check(pfs[best[1]][0][best[2]] < rank[y],
              'the tight quota with fewest winners holds a dearer winner')
        des[best[1]].append(y)
        if explicit:
            quota[y] = (have, best)
    circ = {}
    if explicit:
        memo = {}

        def wm(t, f):
            m = memo.get((t, f))
            if m is None:
                tr = M.trees[t]
                m = memo[(t, f)] = sum(1 << x for x in tr.order[tr.lo[f]:tr.hi[f]]
                                       if inG[x])
            return m
        for y, (have, best) in quota.items():
            C = -1
            for t, f in have:
                C &= wm(t, f)
            check(all(rank[b] < rank[y] for b in bits(C)),
                  'fundamental circuit has a dearer winner')
            check(wm(best[1], best[2]) == C,
                  'assigned quota does not have exactly the circuit as winners')
            circ[y] = C

    Zu = bytearray(n)
    succ = [[] for _ in range(n)]
    indeg0 = [0] * n
    st = dict(n=n, k=k, r=r, comps=0, mc=0, cc=0, zround=0, zboost=0, rcharge=0,
              ratio=0.0, straddles=0, nbig=0, leafmax=0, bratio=0.0, maxins=0,
              zmax1=0, allexact=True)
    for t, tr in enumerate(M.trees):
        oracle = Oracle(rank)
        T = run_budget(tr, oracle, L, K, opts)
        acc = account_budget(tr, T, oracle, rank, inG, markeds[t], des[t], pfs[t])
        for y in des[t]:
            check(acc['S'][y] == pfs[t][1][tr.lpar[y]],
                  'S(y) is not the smallest tight quota')
        budget_guarantee(tr, rank, oracle, [(inG, acc)])
        Z = acc['Z']
        for x in range(n):
            if Z[x]:
                Zu[x] = 1
        for lo, hi in oracle.edges():
            succ[lo].append(hi)
            indeg0[hi] += 1
        st['comps'] += oracle.count
        st['mc'] += T['merge_comps']
        st['cc'] += T['chain_comps']
        st['nbig'] += T['nbig']
        st['straddles'] += acc['nstraddle']
        for key in ('zround', 'zboost', 'rcharge'):
            st[key] += acc[key]
        st['ratio'] = max(st['ratio'], acc['ratio'])
        st['zmax1'] = max(st['zmax1'], acc['z'])
        st['leafmax'] = max(st['leafmax'], T['leafmax'])
        st['maxins'] = max(st['maxins'], T['maxins'])
        st['bratio'] = max([st['bratio']] + [v * L * 4 ** (j - 1) / (6 * n)
                                             for j, v in T['bmerge'].items()])
        st['allexact'] = st['allexact'] and T['allexact']
        del oracle
    z = sum(Zu)
    if st['allexact']:
        check(z * L <= 32 * k * n, '|Z| exceeds (32/L) k n')
    else:
        check(z * L * K <= k * n * (32 * K + 480 * L),
              '|Z| exceeds k n (32/L + 480/K)')
    check(st['cc'] <= 222 * K * k * n, 'chain comparisons exceed 222 K k n')
    if explicit:
        below = closure_below(n, rank, ((x, y) for x in range(n) for y in succ[x]))
        zmask = sum(1 << x for x in range(n) if Zu[x])
        for y, C in circ.items():
            if not Zu[y]:
                check(C & ~zmask & ~below[y] == 0,
                      'an exchange outside Z is not certified')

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

    worst = 0
    prios = [lambda x: (inG[x], -rank[x]),       # outsiders first, dearest first
             lambda x: -rank[x]]                 # dearest first
    for _ in range(n_ext):
        pr = [rng.random() for _ in range(n)]
        prios.append(pr.__getitem__)
    for prio in prios:
        inH, _ = M.greedy(extension(prio))
        check(sum(inH) == r, 'H is not rank sized')
        d = sum(1 for x in range(n) if inG[x] and not inH[x])
        check(d <= z, lambda: f'|G-H|={d} exceeds |Z|={z}')
        worst = max(worst, d)
    st.update(z=z, mistakes=worst, exts=len(prios))
    return st


# ------------------------------------------------------ budget test suites

def suite_budget_self(rng, quick, log):
    """Array structures against the bitmask ones; forecast records (dp) under
    the shifted bands on tiny trees; brute-force verified small matroids."""
    t0 = time.time()
    for fam in FAMS:
        for _ in range(4):
            n = rng.randint(2, 40)
            tr = Tree(n, FAMS[fam](n, rng))
            lt = ltree_from_tree(tr)
            check(sorted(lt.size) == sorted(s for s in tr.size if s > 1) and
                  {sum(1 << x for x in lt.order[lt.lo[v]:lt.hi[v]])
                   for v in range(lt.N)} == {m for m in tr.mask if m.bit_count() > 1},
                  'array tree differs from the bitmask tree')
    for shape in LSHAPES:
        for n in (2, 3, 7, 30, 200):
            lt = ltree(shape, n, rng, 8)
            masks = [sum(1 << x for x in lt.order[lt.lo[v]:lt.hi[v]])
                     for v in range(lt.N)]
            Tree(n, masks)                       # laminar, checked by Tree
    mats, pools = small_matroids(rng, True, lambda s: None)
    nb = 0
    for k in (2, 3):
        for shape in ('comb', 'flat', 'balanced'):
            for _ in range(2 if quick else 6):
                M = lbig_matroid(k, rng.choice([6, 8, 10]), rng, pools, shape)
                if M.n > 13:
                    continue
                Q = M.to_quota()
                check(Q.is_matroid(), 'composed array matroid is not a matroid')
                for _ in range(5):
                    p = list(range(M.n))
                    rng.shuffle(p)
                    G = M.greedy(p)[0]
                    check(sum(1 << x for x in range(M.n) if G[x]) == Q.greedy(p)[0],
                          'array greedy differs from the bitmask greedy')
                nb += 1
    log(f'budget self test: array trees == bitmask trees; {nb} composed array '
        f'matroids brute-force verified, greedy agrees ({time.time()-t0:.0f}s)')
    # forecast records under the shifted bands (not bypassed)
    t0 = time.time()
    tot = dict(cases=0, skipped=0, dp_runs=0, exact_runs=0, pairs=0, misses=0)
    worst = {}
    for exact in (False, True):
        opts = BOpts(exact=exact, dp_cap=18 if quick else 26)
        for L, K in ((4, 1), (4, 2), (4, 3), (8, 1), (8, 2), (16, 1)):
            for shape in LSHAPES:
                for okind in LORDERS:
                    for _ in range(1 if quick else 3):
                        n = rng.choice([6, 9, 13, 17, 24, 31, 40, 56])
                        tree = ltree(shape, n, rng, L)
                        rank = lorder_rank(tree, okind, rng)
                        try:
                            st = budget_lemma_case(tree, rank, L, K, opts, rng, 10)
                        except TooBig:
                            tot['skipped'] += 1
                            continue
                        tot['cases'] += 1
                        tot['pairs'] += st['pairs']
                        tot['dp_runs'] += st['T']['modes'].get('dp', 0)
                        tot['exact_runs'] += st['T']['modes'].get('exact', 0)
                        tot['misses'] += sum(len(P['misses']) for P in st['T']['paths'])
                        w = worst.setdefault((L, K), [0.0, 0.0])
                        w[0] = max(w[0], st['zround'] / n)
                        w[1] = max(w[1], st['zboost'] / n)
    log(f'budget lemma with forecast records (dp), n<=56: {tot}, {time.time()-t0:.0f}s')
    log('   L  K  max Zround/n (32/L)  max Zboost/n (480/K)')
    for (L, K), w in sorted(worst.items()):
        log(f'  {L:2d} {K:2d}  {w[0]:10.3f} ({32/L:5.2f})  {w[1]:10.3f} ({480/K:6.1f})')
    t0 = time.time()
    runs = worst_m = 0
    opts = BOpts(exact=True)
    for M0 in mats:
        M = lmat_from_quota(M0)
        for L in (4, 8):
            for kd in ORDERS:
                for _ in range(1 if quick else 3):
                    rank = matroid_rank_order(M0, kd, rng)
                    st = run_matroid_budget(M, rank, L, 10, opts, rng)
                    runs += 1
                    worst_m = max(worst_m, st['mistakes'])
    for k in (1, 2, 3):
        for shape in ('comb', 'flat', 'balanced'):
            for L in (4, 8, 16):
                for kd in ORDERS:
                    M = lbig_matroid(k, rng.choice([40, 90, 200]), rng, pools, shape)
                    st = run_matroid_budget(M, lmat_order(M, kd, rng), L, 10, opts, rng)
                    runs += 1
                    worst_m = max(worst_m, st['mistakes'])
    log(f'budget matroids end to end, n<=200, L in 4,8,16, explicit circuits: '
        f'{runs} runs, max |G-H| = {worst_m}, {time.time()-t0:.0f}s')
    return pools


def kfor(n):
    """Smallest K >= 14 for which exact insertion is allowed on every path."""
    return max(14, (n + 1).bit_length())


def suite_budget_lemma(rng, n, Ls, log, choices=5, orders=LORDERS):
    """The tree lemma alone at size n, exact insertion."""
    K = kfor(n)
    log(f'budget tree lemma alone, n={n}, K={K} (exact insertion on every path), '
        f'{choices} hidden choices per run, worst over orders {orders}')
    log('     L  shape     big  strad  max|Z|/n   32/L  charge/n  mrg/2(q-1) '
        ' band/6n..  leaf4  ins<=B  merge/n   bill  chain/n  222K  comps/nlog2n   s')
    opts = BOpts()
    for L in Ls:
        for shape in LSHAPES:
            t0 = time.time()
            w = dict(z=0.0, rc=0.0, ratio=0.0, br=0.0, leaf=0, mc=0.0, cc=0.0,
                     ins=0, big=0, strad=0, c=0.0)
            for okind in orders:
                tree = ltree(shape, n, rng, L)
                rank = lorder_rank(tree, okind, rng)
                st = budget_lemma_case(tree, rank, L, K, opts, rng, choices)
                T = st['T']
                w['z'] = max(w['z'], st['z'] / n)
                w['rc'] = max(w['rc'], st['rcharge'] / n)
                w['ratio'] = max(w['ratio'], st['ratio'])
                w['br'] = max([w['br']] + [v * L * 4 ** (j - 1) / (6 * n)
                                           for j, v in T['bmerge'].items()])
                w['leaf'] = max(w['leaf'], T['leafmax'])
                w['ins'] = max(w['ins'], T['maxins'])
                w['mc'] = max(w['mc'], st['mc'] / n)
                w['cc'] = max(w['cc'], st['cc'] / n)
                w['c'] = max(w['c'], st['comps'] / n)
                w['big'] += T['nbig']
                w['strad'] += st['straddles']
            log(f'  {L:4d}  {shape:8s} {w["big"]:5d} {w["strad"]:6d}  {w["z"]:8.5f} '
                f'{32/L:6.4f}  {w["rc"]:8.5f}  {w["ratio"]:8.2f}  {w["br"]:9.3f}  '
                f'{w["leaf"]:5d}  {w["ins"]:6d}  {w["mc"]:7.2f} {merge_bill(n, L)/n:6.0f}'
                f'  {w["cc"]:7.2f} {222*K:5d}  {w["c"]/math.log2(n):9.2f}  '
                f'{time.time()-t0:4.0f}')


def suite_budget_matroid(rng, pools, n, Ls, log, shapes=('comb', 'flat', 'balanced'),
                         ks=(1, 2, 3), orders=ORDERS):
    """The whole reduction at size n, exact insertion."""
    K = kfor(n)
    log(f'budget matroid reduction, n~{n}, K={K}, worst over shapes {shapes} x '
        f'orders {orders}; 4 linear extensions each')
    log('  k     L  runs  big  strad  max|G-H|  max|Z|  |G-H|/n    |Z|/n   32k/L '
        ' comps/n  merge/n  chain/n  comps/nlog2n     s')
    opts = BOpts()
    for k in ks:
        for L in Ls:
            t0 = time.time()
            w = dict(m=0, z=0, mn=0.0, zn=0.0, c=0.0, mc=0.0, cc=0.0, cl=0.0,
                     big=0, strad=0, runs=0)
            for shape in shapes:
                M = lbig_matroid(k, n, rng, pools, shape)
                for kd in orders:
                    st = run_matroid_budget(M, lmat_order(M, kd, rng), L, K, opts, rng)
                    nn = st['n']
                    w['m'] = max(w['m'], st['mistakes'])
                    w['z'] = max(w['z'], st['z'])
                    w['mn'] = max(w['mn'], st['mistakes'] / nn)
                    w['zn'] = max(w['zn'], st['z'] / nn)
                    w['c'] = max(w['c'], st['comps'] / nn)
                    w['mc'] = max(w['mc'], st['mc'] / nn)
                    w['cc'] = max(w['cc'], st['cc'] / nn)
                    w['cl'] = max(w['cl'], st['comps'] / nn / math.log2(nn))
                    w['big'] += st['nbig']
                    w['strad'] += st['straddles']
                    w['runs'] += 1
            log(f'  {k}  {L:4d}  {w["runs"]:4d} {w["big"]:5d} {w["strad"]:5d}  '
                f'{w["m"]:8d} {w["z"]:7d}  {w["mn"]:7.5f}  {w["zn"]:7.5f}  '
                f'{32*k/L:6.4f}  {w["c"]:7.2f}  {w["mc"]:7.2f}  {w["cc"]:7.2f}  '
                f'{w["cl"]:9.2f}  {time.time()-t0:6.0f}')


def suite_budget_scaling(rng, pools, sizes, Ls, log, comb_cap=64000):
    """Fixed L, K, k over a factor 16 in n."""
    K = kfor(max(sizes))
    opts = BOpts()
    log(f'budget scaling, fixed K={K} (asserted chain bill 222K = {222*K} per '
        f'label and tree), exact insertion; matroid comb shapes only up to '
        f'n={comb_cap}')
    for L in Ls:
        for k in (1, 2, 3):
            for shape in ('flat', 'balanced', 'comb'):
                log(f'  [matroid k={k} L={L} K={K} shape={shape}] worst over 3 orders')
                log('        n  |G-H|/n    |Z|/n   32k/L  comps/n  comps/(n log2 n)'
                    '  merge/n  chain/n  depth     s')
                for n in sizes:
                    if shape == 'comb' and n > comb_cap:
                        continue
                    t0 = time.time()
                    M = lbig_matroid(k, n, rng, pools, shape)
                    w = [0.0] * 6
                    for kd in ('random', 'against', 'losers'):
                        st = run_matroid_budget(M, lmat_order(M, kd, rng), L, K,
                                                opts, rng, n_ext=1)
                        nn = st['n']
                        vals = [st['mistakes'] / nn, st['z'] / nn, st['comps'] / nn,
                                st['comps'] / nn / math.log2(nn), st['mc'] / nn,
                                st['cc'] / nn]
                        w = [max(a, b) for a, b in zip(w, vals)]
                    log(f'    {M.n:6d}  {w[0]:7.5f}  {w[1]:7.5f}  {32*k/L:6.4f}  '
                        f'{w[2]:7.2f}  {w[3]:12.2f}      {w[4]:7.2f}  {w[5]:7.2f}  '
                        f'{max(t.depth() for t in M.trees):5d}  {time.time()-t0:4.0f}')


def suite_budget_lscaling(rng, sizes, Ls, log):
    """The tree lemma alone over a factor 16 in n, all tree shapes."""
    K = kfor(max(sizes))
    opts = BOpts()
    log(f'budget tree-lemma scaling, fixed K={K}, exact insertion, 3 hidden '
        'choices, orders random and riffle')
    for L in Ls:
        for shape in LSHAPES:
            log(f'  [lemma L={L} K={K} shape={shape}]')
            log('        n  max|Z|/n    32/L  comps/n  comps/(n log2 n)  merge/n'
                '  chain/n  maxM     s')
            for n in sizes:
                t0 = time.time()
                w = [0.0] * 5
                mm = 0
                for okind in ('random', 'riffle'):
                    tree = ltree(shape, n, rng, L)
                    st = budget_lemma_case(tree, lorder_rank(tree, okind, rng),
                                           L, K, opts, rng, 3)
                    vals = [st['z'] / n, st['comps'] / n,
                            st['comps'] / n / math.log2(n), st['mc'] / n, st['cc'] / n]
                    w = [max(a, b) for a, b in zip(w, vals)]
                    mm = max(mm, st['T']['maxM'])
                log(f'    {n:6d}  {w[0]:8.5f}  {32/L:6.4f}  {w[1]:7.2f}  {w[2]:12.2f}'
                    f'      {w[3]:7.2f}  {w[4]:7.2f}  {mm:5d}  {time.time()-t0:4.0f}')


def budget_battery(seed, quick):
    """Fixed battery for the budget mutants; returns on the first failure."""
    rng = random.Random(seed)
    mats, pools = small_matroids(rng, True, lambda s: None)
    opts = BOpts()
    count = 0
    for L, n in ((4, 60), (4, 300), (8, 500), (16, 900)) + \
            (() if quick else ((64, 1500), (4, 1200))):
        for shape in LSHAPES:
            for okind in LORDERS:
                tree = ltree(shape, n, rng, L)
                budget_lemma_case(tree, lorder_rank(tree, okind, rng), L, 12,
                                  opts, rng, 5)
                count += 1
    dp = BOpts(exact=False, dp_cap=18)
    for L, K in ((4, 1), (4, 2), (8, 1)):
        for shape in LSHAPES:
            tree = ltree(shape, rng.choice([9, 14, 20, 28]), rng, L)
            try:
                budget_lemma_case(tree, lorder_rank(tree, rng.choice(LORDERS), rng),
                                  L, K, dp, rng, 8)
                count += 1
            except TooBig:
                pass
    for M0 in mats:
        run_matroid_budget(lmat_from_quota(M0),
                           matroid_rank_order(M0, rng.choice(ORDERS), rng),
                           4, 10, opts, rng)
        count += 1
    for k in (1, 2, 3):
        for shape in ('comb', 'flat', 'balanced'):
            for L in (4, 16):
                for kd in ORDERS:
                    M = lbig_matroid(k, 150 if quick else 400, rng, pools, shape)
                    run_matroid_budget(M, lmat_order(M, kd, rng), L, 12, opts, rng)
                    count += 1
    return count


def run_budget_mutants(seed, quick, log):
    MUT.clear()
    t0 = time.time()
    count = budget_battery(seed, quick)
    log(f'unmutated budget battery: {count} runs pass ({time.time()-t0:.0f}s)')
    global ONLY_FINAL
    for name in list(BUDGET_MUTANTS) + list(OLD_ON_BUDGET):
        desc = BUDGET_MUTANTS.get(name) or MUTANTS[name] + ' [old mutant, budget run]'
        MUT.clear()
        MUT.add(name)
        verdicts = []
        for final in (False, True):
            ONLY_FINAL = final
            try:
                budget_battery(seed, quick)
                verdicts.append('NOT CAUGHT')
            except AssertionError as e:
                verdicts.append('caught: ' + str(e)[:80])
            finally:
                ONLY_FINAL = False
        log(f'  {name:16s} {desc}\n      all assertions      -> {verdicts[0]}'
            f'\n      end guarantee only  -> {verdicts[1]}')
    MUT.clear()


def run_budget_suites(args, rng, log):
    only = set(args.only.split(',')) - {''}

    def want(name):
        return not only or name in only

    t0 = time.time()
    pools = None
    if want('self') or want('matroid') or want('scale'):
        if want('self'):
            pools = suite_budget_self(rng, args.quick, log)
        else:
            pools = small_matroids(rng, True, lambda s: None)[1]
    n = args.bn or (2500 if args.quick else 10000)
    Ls = [int(x) for x in args.bL.split(',')] if args.bL else [64, 256, 1024, 4096]
    if want('lemma'):
        suite_budget_lemma(rng, n, Ls, log)
    if want('matroid'):
        suite_budget_matroid(rng, pools, n, Ls, log)
    sizes = [500, 1000, 2000, 4000, 8000] if args.quick else \
        [4000, 8000, 16000, 32000, 64000]
    sLs = [int(x) for x in args.bL.split(',')] if args.bL else \
        ([64, 1024] if args.quick else [256, 4096])
    if want('scale'):
        suite_budget_scaling(rng, pools, sizes, sLs, log)
    if want('lscale'):
        suite_budget_lscaling(rng, sizes, sLs, log)
    log(f'all budget assertions passed ({time.time()-t0:.0f}s)')


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--quick', action='store_true')
    ap.add_argument('--mutants', action='store_true')
    ap.add_argument('--seed', type=int, default=20261226)
    ap.add_argument('--only', default='')
    ap.add_argument('--budget', action='store_true',
                    help='PRICE_BUDGET.md schedule (suites: self, lemma, '
                         'matroid, scale, lscale; select with --only)')
    ap.add_argument('--bn', type=int, default=0,
                    help='size for the budget lemma/matroid suites (default 10000)')
    ap.add_argument('--bL', default='',
                    help='comma separated values of L for the budget suites')
    args = ap.parse_args()

    def log(s):
        print(s, flush=True)

    rng = random.Random(args.seed)
    if args.mutants:
        if not args.budget:
            run_mutants(args.seed, args.quick, log)
        run_budget_mutants(args.seed, args.quick, log)
        return
    if args.budget:
        run_budget_suites(args, rng, log)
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
