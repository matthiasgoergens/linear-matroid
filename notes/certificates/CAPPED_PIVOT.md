# Stop expensive comparison covers early

Many matroid predictions can be tested against the same n keys. A
few terrible predictions should not consume the budget intended for
the promising ones. We give a comparison bound **linear in the sum
of the caps** inside the usual batch logarithm. Then we use it to
combine overlapping local predictions with unrelated reference bases.

## The batch

Each request gives a graph of proposed inequalities on n ≥ 1 keys and
a nonnegative integer t. Use a common uniform random permutation for
all the [pivot scans](PIVOT_COVER.md). An edge is active when its
proposal is wrong. Visit the vertices in permutation order, keeping
a vertex if it has no earlier kept active neighbour. All other vertices
are victims. The victims cover the active edges.

For each graph return the **exact victim set** if its size is at most
its cap t, and overflow otherwise. Let τ be the minimum vertex cover
size of its active edges, unknown to the algorithm. Expected comparisons
on each order are

    O(n log₂(2 + Σ min(τ,t+1)/n)).                             (1)

No estimate of τ is needed. One can leave some or all caps infinite.
This sharpens [joint pivot scans](PRICED_WITNESS.md#1-many-covers-one-charge-for-the-ground-set).
Overflow refers to the actual random scan. A small minimum cover
can still overflow. We have E victims ≤ 2τ by pivot symmetry, so
for τ ≤ (t+1)/4 the probability of overflow is at most 1/2.

The scale of (1) is needed in general. In disjoint groups of b keys
request one graph per within-group pair, with just that edge and
cap one. Its victim set is nonempty exactly for a wrong guess. The
answers sort every group. Taking b dividing n, the sum of cap charges
is O(nb) and the uniform-order entropy is Ω(n log b) for b ≥ 2.

## Recursion and exactness

Realise the permutation by independent uniform arrival times in [0,1].
At a call on m ≥ 2 keys split the time interval proportionally into
A,B,C of lengths 1/2, 1/4, 1/4 in this order. Recurse just on A ∪ B
using its induced graphs and unchanged caps. Within a call the times
are independent uniforms on its interval conditional on its key set.
In particular the recursion must use the **same** times. Empty or
singleton calls have no victims. A full prefix may repeat, with
geometric tail. Comparisons used internally by the batches have fresh
coins.

A graph overflowing in the prefix overflows in the full scan since
suffix visits cannot change earlier decisions. For every other graph
the kept prefix vertices are known.

1. For each vertex in C test for an active edge to a kept prefix
   vertex, splitting by proposal direction. For each direction
   include the vertex itself in the appropriate extremum request
   and guess it wins. Use [sparse extrema](../batches/SPARSE_MAXIMA.md)
   jointly. Each wrong guess charges a suffix vertex already retired
   by the prefix, at most twice per graph.
2. Among surviving vertices in C learn all edge directions, using
   [graph correction](../batches/BUCKET_GRAPH.md) on the union. For
   repetitions choose one of the proposals. Each wrong guess charges
   a surviving active edge in some graph. Finish the scans for free
   and apply the original caps.

These are exactly the decisions of the full scans. No future step
needs an identity of the first pivot. With W total wrong guesses the
local expected comparison bill is O(m log₂(2+W/m)).

## Why the last expensive call is affordable

The issue is the call **just before** overflow is discovered. We need
to bound the bill even if a bad graph looks good in the prefix.
Here is the counting fact we use twice.

Mark l disjoint nonempty sets, each of size at most two. Include
vertices by independent fair coins and count the marks X entirely
included. Then

    l Pr[X ≤ t] ≤ 4(t+1).                                      (2)

For each mark force all its vertices in. At most four tapes map to
one tape. No other mark changes. Thus the number of tapes with
X ≤ t is at most four times the number hitting that particular mark
with X ≤ t+1. Sum over marks. Each image tape is counted at most
t+1 times. For singleton marks replace four by two.
[Lean](../../LinearMatroid/CappedPivot.lean) checks this finite counting
argument in `forceBound` given a forcing map with the stated fibre
and unchanged-mark properties.

Fix one graph in the current call and let F mean at most t victims
among vertices visited in A. For infinite t use just the uncapped
bounds below. A maximal matching has size l ≥ τ/2 since its endpoints
cover. Each of its edges inside A forces a distinct victim there.
By (2),

    τ Pr[F] ≤ 8(t+1).

Condition on A and its internal scan. Two kinds of work remain.

* Some outside vertices are **already retired by A**. If there are z
  of these, each goes independently to B or C with equal probability.
  Each such vertex in B is a prefix victim. By (2) for singletons,
  z times the probability of no prefix overflow is at most 2(t+1).
  This bounds the expected number in C charged in step 1 from this
  source. Unconditionally the number is also bounded in expectation
  by 2τ, since they are all victims of the full scan.
* Ignore those retired vertices. The rest continue a fresh uniform
  scan on an induced graph of cover size at most τ. Expected victims
  are at most 2τ. The expected number of active edges still live
  after B is at most τ. Indeed for each edge fix all other arrival
  times. Survival requires both endpoints in C and both live at the
  midpoint of the remaining interval when omitted. If possible, every
  placement of the first endpoint in B and the second in C makes
  the first take the second. The two regions have equal area. Sum
  these probabilities by the fractional matching argument of
  [pivot cover](PIVOT_COVER.md#the-random-scan). These bills are
  incurred only if F holds. Drop the further requirement of no
  overflow in B for an upper bound. Their expectation is therefore
  O(τ Pr[F]).

Together this costs O(min(τ,t+1)) wrong guesses per graph in
expectation. We used a common permutation and no independence
between graphs. The extra split at A is only for this proof.

Write Q for the sum in (1). Each induced graph has minimum cover size
at most its original one. At depth j the expected number of keys is
at most n(3/4)^j. Joint concavity and monotonicity of the perspective
m log₂(2+W/m) bound the expected bill there by

    O(n (3/4)^j (j + log₂(2 + Q/n))).

Summing proves (1). The recursion and probability argument beyond
the forcing count are written proofs.

## Predict locally with different bases on overlapping blocks

Here is a sufficient condition for the general linear comparison
conjecture. Give a menu of nonempty sets Uᵢ, each with **its own**
reference basis Bᵢ of the full matroid and cap tᵢ. Repetitions are
allowed. Suppose

* Σ(tᵢ+1) = O(n).
* Each projection onto Uᵢ, contracting Bᵢ outside Uᵢ and deleting
  the remaining exterior, can be optimised in expected O(|Uᵢ|)
  comparisons with a common constant. For instance these projections
  could all be laminar.
* On the actual order, let τᵢ be the minimum cover size of improving
  fundamental exchanges at Bᵢ crossing the cut Uᵢ. Among indices
  with 4τᵢ ≤ tᵢ+1 there exist nonnegative weights wᵢ satisfying

      Σ_{i : x ∈ Uᵢ} wᵢ ≥ 1    for every x,
      Σ wᵢ |Uᵢ| ≤ C n,         Σ wᵢ τᵢ ≤ n/16.

Here C ≥ 1 is constant. The weights and τᵢ can be hidden. The sum
of the **unweighted** block sizes can be quadratic. The menu may
come from an earlier linear preparation. The claim is conditional
on having such menus on every input of every minor needed for repair.

Let G be the optimum. If Hᵢ is the optimum of projection i,

    |Hᵢ △ (G ∩ Uᵢ)| ≤ τᵢ.                                    (3)

Indeed both are bracketed by the [two endpoints](../exchanges/EXCHANGE_BOUNDARY.md#the-two-endpoints)
for that block at that reference, whose gap is at most the crossing
matching number. This is a statement about **all membership bits**
inside one block. No other block needs to use the same basis.

Run (1) independently seven times, keeping the smallest returned
cover for each block. Write vᵢ for its size. Discard blocks with
seven overflows. Use the following public linear program over the
retained indices and private fallback weights zₓ ≥ 0.

    minimise     Σ wᵢ vᵢ + (1/2) Σ zₓ
    subject to   zₓ + Σ_{i : x ∈ Uᵢ} wᵢ ≥ 1    for every x,
                 Σ wᵢ |Uᵢ| ≤ C n,     wᵢ ≥ 0.

The expected value is at most n/8 + n/256. To see this, keep the
hidden weights of surviving blocks. Their expected cover cost is
at most 2 Σ wᵢ τᵢ since even the full first scan bounds the minimum
returned size whenever any scan succeeded. Each point's uncovered
fraction has expectation at most 1/128. Indeed truncate its original
covering weights to a suballocation of total one and count the lost
weight there. Each good index is lost with probability at most
2^(−7), regardless of correlations across indices.

## Avoid solving the entire menu

Take an optimal public solution. Draw repeatedly from the weights
wᵢ and a common stop option of weight 1/64, normalising by their
sum including the stop option. On drawing i solve its projection
and assign each still unassigned label in Uᵢ its local bit. On
stopping give remaining labels independent fair bits. The expected
total volume solved is at most 64 C n by geometric waiting.

At label x put a = Σ_{i : x ∈ Uᵢ} wᵢ and let b be the weight of
covering blocks giving the wrong bit. Write λ = 1/64. The first
relevant draw is proportional to the weights on those blocks and
the stop option. The provisional error probability is therefore
(b + λ/2)/(a + λ).

Independently keep this provisional answer with probability
min(1,a+λ), replacing it with a fair bit otherwise. For a+λ ≥ 1
the error is at most b + λ/2. For a+λ < 1 it becomes exactly
b + (1−a)/2 ≤ b + zₓ/2. Thus in both cases the bound is
b + (zₓ+λ)/2.

Summing the thinned bound and using (3), the expected symmetric
difference is at most

    n/8 + n/256 + n/128 = 35n/256 < 5n/32.

[Fresh prediction repair](../repair/THINNED_SQUARE.md) now gives
exact expected linear comparisons under the menu hypothesis.
Constructing such menus for arbitrary matroids remains open. The
tests alone do not find the blocks or their reference bases.

## It would suffice to reach a fraction of the labels

There is a second route using [the local record prior](../prediction/LOCAL_RECORD.md).
Keep the same menu cost and local solvability conditions. This time
ask only for a **fractional packing** on good indices. Namely

    Σ_{i : x ∈ Uᵢ} wᵢ ≤ 1   for every x,
    W = Σ wᵢ |Uᵢ| ≥ α n,      Σ wᵢ τᵢ ≤ W/24,

where α > 0 is any fixed constant and 4τᵢ ≤ tᵢ+1 on the support.
We can even ask only for E W ≥ α n on the local record priors, with
the cost assumptions in expectation and the last inequality also
in expectation. No particular label needs a lower bound on coverage.

After seven scans maximise

    Σ wᵢ (d |Uᵢ| − (2+η) vᵢ)

under the public packing constraints on successful indices, where
d = 0.1735 and η = 0.001. Restricting the hidden packing to surviving
indices shows the expected score is at least

    [d · 127/128 − (2+η)/12] E W > 0.005 E W.

Use the same draw procedure on the public optimiser with stop weight
one. Expected volume is at most n. For each x with incident weight
a ≤ 1 keep its assignment with probability (1+a)/2 if assigned.
Make **no guess** otherwise. Each incident block now supplies the
guess at x with probability exactly wᵢ/2. By (3) the expected score
d times guesses minus (2+η) times mistakes is at least half the
expected LP score.

If the general linear bound fails, the record prior limits this
gain to the record price times expected comparisons, hence o(n)
along a sequence with diverging rate. This contradicts the bound
above. In particular on such a sequence the expected **maximum**
volume of these hidden packings must be o(n) for every such cheap
menu, even one constructed after a linear comparison experiment.
The restriction to good indices and the average crossing cost both
matter. This gives a test for proposed hard examples.

## Checks

[The exhaustive check](../../scripts/check_capped_pivot.py) compares
the merge with a direct scan for every simple graph through five
vertices, every order, every prefix length and caps zero through
n−1. It also exercises skipping the surviving suffix once the
prefix and its suffix victims together exceed the cap. It uses
explicit active edges and checks decisions, not comparison cost.
