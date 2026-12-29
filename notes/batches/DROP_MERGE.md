# Exact greedy increments priced by marginal drops

[One repair for the whole tree](SIGNED_JUMPS.md) improves the
bound for submodular greedy increments to O(n H log₂(2HD) log₂(2D))
expected comparisons. For bounded marginal drop counts D this matches
the ordinary matroid rate, with H = 1 + log* n.

Let f be a known submodular function on n ≥ 1 keys. We want its
greedy increment vector in an unknown strict order. Define

    fₓ(S) = f(S+x) − f(S),
    Dₓ = maximum number of strict decreases of fₓ along one
         increasing chain of subsets avoiding x,
    D = max(1, maxₓ Dₓ),       H = 1 + log* n.

**Theorem (written proof).** Exact recovery costs expected

    O(n H log₂²(2HD))

key comparisons on every order. Only comparisons are counted.
Structural computation can be exponential. No integrality or
monotonicity of f is required.

For a batch of matroids take the rank of the union of all occurrences
of the indicated keys in their direct sum. The increments count wins
per key and [determine every canonical basis](../repair/COUNT_REPAIR.md#from-counts-to-answers).
One key may win or lose millions of copies in a single change.
The bound counts that as one drop. For D polynomial in H this gives
O(n H log₂²(2H)) independently of multiplicities. For ordinary matroids
the [single-use bound](../general/FUTURE_TREES.md) is still better by
one logarithm. For large D compare [one forest](DROP_CODE.md#how-much-information).

The [drop code](DROP_CODE.md) already makes *prediction* cheap, but
the old error charge was the number of copies at a bad key. The new
step is an exact merge. We solve two extreme problems around the
bad keys and find which other keys can feel the difference. This
costs a few recursive calls on small sets of priorities. Crucially
we never have to recurse on a function obtained by fixing a key at
an intermediate count.

## 1. Two facts about whole keys

A packet T has marginal f(T ∪ S) − f(S). It drops at most
∑_{x in T} Dₓ times along any chain avoiding T. Expand it as a sum
of individual marginals in a fixed order on T. Each summand sees
the chain with a fixed prefix of T added and is nonincreasing.
In particular combining disjoint packets of size at most b makes
the new maximum at most bD. Deleting or contracting whole keys,
taking ordered slices and taking their direct sum on disjoint keys
preserve the bound D. So does reversing by duality, since complement
reverses the chain and negates the marginal up to a modular shift.

Let K be the exceptional keys and W the others. Write f⁺ for deletion
of K and f⁻ for contraction, both on W. Write Δ for greedy increments
in the actual order on the indicated ground. For every order on W,

    Δf⁻ ≤ Δf⁺,        |supp(Δf⁺ − Δf⁻)| ≤ D |K|.             (1)

Indeed at the next key x after prefix S the gap is exactly the drop
of the K marginal from S to S+x. Moreover every interleaving of K
has increments on W between these same endpoints. For matroid copies
the same sandwich holds for the *sets* of winning copies at each
key by predecessor inclusion. It also holds after any fixed mixture
of deletion and contraction of the copies of K.

## 2. A small positive support can be found without its order

Here is the comparison subroutine. A public poset P is known to hold.
A target function F has drop bound D. We have a public vector y
such that on **every** extension of P,

    ΔF ≥ y,        |supp(ΔF − y)| ≤ r.

We want ΔF. For a lower target reverse the order, replace F by
S ↦ F(E−S) − F(E) and negate y. Modular shifts on both sides
are harmless.

For A a set of keys write ↓A for its P-downclosure, including A.
With y additive define

    h(A) = F(↓A) − F(∅) − y(↓A).

On ideals the difference is nondecreasing because each legal
one-key step occurs in an extension. It is submodular there by
modularity of y. Downclosure preserves unions and maps intersections
inside intersections, so h is monotone submodular on all subsets.
Along **any** chain h increases strictly at most r times. The nested
downclosures can be refined into one legal order. In the real order
Δh = ΔF − y.

### Solving a restriction of h

For any requested subset A assign each key in ↓A to its earliest
successor in A, allowing itself. This is one [set minima](../../THEORY.md#verification-and-sampling)
batch of expected linear cost. The packets are disjoint. For each
prefix of A their union is exactly its downclosure. Thus an ordinary
greedy increment solve on F grouped into these packets, subtracting
the y totals, gives Δ(h restricted to A). Keys outside ↓A are deleted.
Split long packets into consecutive pieces of at most b keys in any
public internal order and sum their increments. If the original
size is u, at most |A|+u/b priorities suffice and their drops are
bounded by bD. Splitting ties uses public IDs. We need no inherited
drop guarantee on h itself.

### Filtering

Take an independent sample S at rate p = 1/b. Compute Δ(h restricted
to S) by the preceding method. For each key x keep it exactly if its
h increment over its earlier sampled keys is positive. Sampled keys
can be read off directly. Here is why one set-maxima batch suffices
for all other keys even though the sampled answer is unordered.

Call a subset of S tight if its computed increments sum to h on
that subset. Prefixes are tight and every subset has sum at most
its value. Among tight sets A with h(A+x) = h(A) take the least,
if any. It exists whenever there is such a set. Indeed for two
witnesses A,B, submodularity on A+x,B+x and monotonicity give

    h((A∩B)+x) + h(A∪B) ≤ h(A) + h(B).

The sampled modular lower bound forces equality, tight intersection
and zero marginal there. The earlier sampled prefix spans x exactly
when it contains this least witness. Compare x with its maximum,
handling empty and absent witnesses directly.

Every actual positive jump survives by diminishing returns. The
test ignores x's own coin, and sampled survivors are precisely the
sampled jumps. Thus the expected survivor count is at most r/p.
Solve h on the survivors by the same packet method. Omitted keys
have zero marginal even in the full scan and may be skipped, since
adding a zero-marginal key changes no subsequent values. This gives
all Δh and hence ΔF.

## 3. Merge a public split exactly

For now f is a grouped matroid rank. Suppose we have ordered parts,
and g is the direct sum of their slices, each contracting all earlier
parts and restricting to its own. A public reference basis B saturates
the part prefixes. Let K cover all crossing exchanges at B whose
winner-before-loser direction is uncertified. Suppose we have already
solved g exactly, obtaining y = Δg. We will recover Δf.

For the proof alone force K to agree with B in both matroids, by
contracting its selected occurrences and deleting the rest. On W
the two forced greedy answers agree on every compatible order.
Indeed exchanges at the induced reference are the old exchanges
on surviving occurrences. Every crossing is certified. Apply the
[zero-crossing argument](../exchanges/IMPROVING_CUTS.md#one-direction-is-enough-to-certify-a-block)
after fixing. Slicing at B commutes with those fixings by contracting
external basis members. Therefore the intervals in (1) for f and g
intersect coordinatewise, so

    Δg⁻ ≤ Δf⁺,       Δf⁻ ≤ Δg⁺.                              (2)

Each cross difference has support at most 2D|K| by (1) since it
vanishes wherever both intervals are points. This is the only use
of the partially fixed problems.

### Four applications of Section 2

A known greedy vector constrains the order by a poset. Its tight
sets are closed under union and intersection and include every true
prefix. Require each key to follow all other members of the least
tight set containing it. Every ideal is then a union of tight sets,
so every extension gives that vector. See [the tight-set argument](JOINT_FOREST.md#finding-the-components-without-the-order).

1. Add the constraints of y to the certified comparisons. Obtain
   Δg⁺ by comparing with y on W. Formally stay on the whole ground,
   extending g⁺ by the modular weights y on K. Its difference from
   y is nonnegative and supported on at most D|K| keys by (1).
2. Obtain Δg⁻ the same way in reverse.
3. Restrict the transitively closed order to W and add the constraints
   of both endpoint answers. Use Δg⁻ as the lower forecast for Δf⁺.
4. Use Δg⁺ as the upper forecast for Δf⁻.

Every W extension in steps 3–4 extends to a full order satisfying the
earlier constraints, because all paths through deleted keys were
retained as precedences. Thus (2) holds on the entire required family.
All four target functions have drop bound D.

### One last packet solve

Let J be the keys where Δf⁺ and Δf⁻ differ. Keep K ∪ J active.
Use just the combined dependency orders of the two f endpoints on W,
closing transitively. In any extension and any interleaving of K,
each frozen key in W−J contributes its known common increment.
Consequently adjacent allowed swaps involving a frozen key preserve
the entire vector. The other key's increment is unchanged because
the two sum to a fixed difference.

Fix the true active order abstractly. Move each frozen key as late
as possible, immediately before its earliest active successor in the
closed order, or to the very end if none. Within each packet use a
public topological order of the frozen members, with the active key
last. This is a legal order. It agrees with the original on active
keys, hence is reachable by adjacent swaps involving a frozen key:
add the active chain and use connectivity of linear extensions.

As before one batch of set minima determines the assignment without
sorting active keys. Omit the trailing frozen keys. Solve f grouped
by the resulting packets, splitting at b and summing pieces. Subtract
the known frozen contributions to get each active increment. This
completes the exact merge with at most (D+1)|K|+u/b priorities in
the last solve.

## 4. Obtain the splits and sum the recursion

Fix b = ⌈4096 H⌉ for the whole computation. Use a current drop
bound d, initially D. At size u write l = ⌈log₂ u⌉ and

    c = ⌈log₂(C d b²)⌉,       a = 2^c l

for a sufficiently large absolute C. Sort directly when l ≤ 16c.
Otherwise use a single splitting node of [packet rates](../packets/PACKET_RATE.md#length-first)
with cap a and c passes, using [drop counters](DROP_CODE.md#application-to-repeated-keys-with-unbounded-multiplicity)
for the bad groups. For clarity, the local guarantee used here is

    expected work O(uc²),      expected |K| = O(u/2^c).

Indeed the true split closes components on inserting keys, with
at most u/(a+1) triggers. Sample anchors at rate 1/l. There are
expected O(u/2^c) permanent exceptions, including triggers. In each
pass [replace the reference](../general/KEY_FLOOD.md#why-the-plan-survives)
using the public relative order of good groups. With v bad groups
the hypothetical message uses at most 4cv + O(u/2^c) bits. This
includes at most c bits per bad group to recover all counts given
the good chain, by the drop code. The two forecast searches give
at most v/4 plus the permanent count plus O(u/2^c) bad groups next
time. Summing the geometric recurrence gives the stated cover bound.
Search publicly for a minimum cover including the triggers, requiring
[the whole-key slice conditions](../general/GROUP_FUTURE.md#1-which-trees-count)
including saturation before each trigger. The hidden replacement
passes these tests since the trigger is last in its block.

Refine each closed block into its nontrigger part and the singleton
trigger last. This only adds crossings incident to K. The nontrigger
slice components and the final components have size at most a.
Solve those components recursively and take the fixed singleton
answers. This gives exactly the g needed in Section 3. Call these
recursive edges ordinary, and call recursive packet solves auxiliary.

Here are explicit safeguards ensuring every recursive problem shrinks.
Repeat the split search with fresh randomness until

    r = 2d |K| ≤ u/(4b²).

The expected number of trials is at most two by Markov for large C.
For each Section 2 invocation redraw if the sample exceeds 4u/b,
before solving it. Restart that invocation if the survivor set exceeds
u/b. A fresh trial fails with probability at most 1/4+1/4 by the
unconditional estimates, even if early rejection skips the survivor
computation. Use u of the parent for these caps. Each recursive packet
call has at most 5u/b keys, including after splitting. Thus the four
invocations cost at most 80u/b expected auxiliary keys, and the last
packet solve at most 2u/b. Filter and assignment overhead is expected
O(u). One can skip the entire merge for K empty. These estimates
condition on entry and use fresh coins. Actual recursive answers are
unique and do not depend on private solver coins.

A generation follows only ordinary edges, starting from the root
or from any auxiliary call. Ordinary edges preserve d. The
[two-step estimate](../../LinearMatroid/PacketRate.lean) gives a
grandchild of size at most l whenever the child also splits.
Indeed its ceiling log is at most c + ⌈log₂ l⌉ and exceeds 16c.
Thus there are at most 4H internal visits per key, with disjoint
children. A generation starting with m keys has expected local bill
O(m H c²) and spawns at most 4H · 82m/b ≤ m/2 expected auxiliary
keys. In generation i use d = D b^i by the packet lemma. Then
c = O((i+1) log₂(2HD)). The geometric sum with weights (i+1)²
proves the claimed expected cost. Induction on key count proves
correctness and almost sure termination. No drop bound was needed
on any partial fixing or downclosure extension.

## 5. General submodular functions

For integer f subtract the empty value and add a large modular term
to make the function monotone. Use [symmetric copies](../repair/COUNT_REPAIR.md#replace-the-constraints-by-symmetric-copies).
These changes preserve marginal drops.

For real f retain only which elementary diminishing-return squares
are strict. This pattern is a finite rational linear system of
equalities and strict inequalities. A rational point exists by
rational elimination and density in the solution space of the
equalities. Scale it to obtain an integer submodular function.
Strict decreases on chains are counted by refining to one-key
steps, so the maxima Dₓ are unchanged. Solve the integer problem
and choose any order yielding its vector. It is connected to the
true order through adjacent swaps preserving that vector by the
tight-set poset. Each such swap has zero transfer, hence preserves
the real vector too. Evaluate f along the chosen order. This is a
comparison-tree statement with the submodular data known exactly.

## Verification and scope

[DropMerge.lean](../../LinearMatroid/DropMerge.lean) checks the
packet drop inequality, the endpoint identity, intersection of tight
zero witnesses, the filter test, frozen swaps and a size inequality
for one untruncated batch of auxiliary calls. [DropCode.lean](../../LinearMatroid/DropCode.lean)
and [PacketRate.lean](../../LinearMatroid/PacketRate.lean) cover other
ingredients. The algorithm, its composition and the expected bound
are written proofs.

[The finite check](../../scripts/check_drop_merge.py) exercises
50,855 improving covers, 46,933 frozen-key reconstructions and
443,469 sample tests on 524 grouped binary inputs. It includes
the helper jump bound on arbitrary chains. It does not implement
the comparison populations or establish the asymptotics.

The linear-comparison question for ordinary matroids remains open.
The argument does show that the [slope obstruction](SLOPE_GAP.md)
to compressing the number of copies is avoidable for exact comparison
algorithms even without exploiting the special form of weighted
selection.
