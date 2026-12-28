# When does getting the ranks right suffice?

[A fixed staircase captures the general comparison problem](../structure/STAIRCASE_RATE.md).
Additive rank error d reduces exact optimisation to the comparison
rate on d labels, independently of tree height. Even a slowly growing
allowance can encode arbitrary instances with essentially no loss in
the comparison rate.

Two rank functions can differ by at most one everywhere and have
[disjoint optimal bases](../trees/RANGE_RELEASE.md#why-not-skip-the-low-bands-by-rounding-the-query).
There is a useful exception when **one** rank function comes from
a shallow quota tree. The other matroid can be arbitrary.

Let J be a laminar matroid of height h ≥ 1, counting quota nodes
on a longest path. Include zero quotas and count a root if used.
Let M be any matroid on the same labels. Write

    e = max_S (r_M(S) − r_J(S)),
    f = max_S (r_J(S) − r_M(S)).

For the same strict weight order write G,H for the greedy bases of
M,J respectively. Then

    |G − H| ≤ 4h e + 2h f.                                    (1)

**Only two kinds of rank tests are needed.** For e test just unions
of quota nodes. For f one may use the actual nullity |H|−r_M(H).
No comparison transcript from the quota algorithm is needed.
In particular H may be dependent in M. The two ranks need not agree.

For equal total ranks the worst number of misses lies between
max(e,f) and 6h max(e,f) using the all-subsets definitions. For
the lower bound put a maximising subset first. The difference
in winner counts within this prefix is its rank discrepancy.
Thus for partition matroids (h = 1) and other bounded-height trees
these notions of approximation agree to constant factors.

## First proof for one layer, by two colours

Consider disjoint groups Aᵢ ∪ Bᵢ, each with all its sources Aᵢ
cheaper than all its targets Bᵢ. Ignore labels outside the groups,
which can only increase target wins. Write r for the true rank,
W for the union of sources, q for their number. Suppose

    r(union of any subfamily of groups) ≤ its source count + e,
    r(W) ≥ q − f.

The number of target winners is at most 4e+2f. Here is a constructive
way to exhibit the two subfamilies that witness the bound.

Use the [whole-block lemma](INTERVAL_BARRIER.md#how-to-measure-the-error-of-a-partition-prediction).
Open groups in order of first target, appending targetless groups.
With D the union of already opened groups, the bill for opening A,B is

    b = r(D ∪ A ∪ B) − r(D ∪ A).

The bills sum to at least the number of target winners. Colour each
new group red or blue, keeping unions U,V and writing Z for all
sources opened so far. Choose red when

    g = r(U ∪ A) − r(U) ≥ r(V ∪ A) − r(V),

and blue otherwise. The potential

    2(r(U) + r(V)) − r(U ∪ Z) − r(V ∪ Z)

increases by at least b. Indeed in the red case the increase p in
r(U) is at least g+b by diminishing returns. The two subtracted
terms increase by at most p and g respectively. The blue case is
symmetric. This potential argument even permits overlapping groups.

At the end r(U)+r(V) ≤ q+2e and both subtracted terms are at least
q−f. This proves the claim. A large bill forces a large discrepancy
on one of two explicitly constructed unions, unless the source set
itself has large nullity.

Apply the result one depth at a time. Give each rejected label
its smallest tight quota node in J. The selected labels under
that node all precede the rejection because some containing node
was full at rejection and remains full. Use these selected labels
as sources and the rejections assigned to the node as targets.
Nodes at one depth are disjoint. Their group unions have J-rank
exactly their source count by tightness and independence of H.
Enlarging the groups to the full nodes preserves this rank and
can only raise M-rank. The nullity of any subset of H is at most
that of H. Sum over depths to get (1).

[BlockPrediction.lean](../../LinearMatroid/BlockPrediction.lean) checks
the opening invariant. [RankColours.lean](../../LinearMatroid/RankColours.lean)
constructs the colouring from the sequence of bills and checks the
potential and discrepancy bound. Group formation and the depth
decomposition above are written arguments.

## Second proof, with overlapping prerequisites

This extends the [random cut](RECEIPT_CUT.md) to a dependent source
mask H of arbitrary size. Partition its complement into target
groups. Group i requires sources Aᵢ ⊆ H cheaper than its targets.
Each source occurs in at most h groups. No tree is required.

Select groups independently at rate p. Let C be their required
sources, X their targets. With b the original number of target
winners, set

    a = |H| − r(H ∪ X),        u = r(C ∪ X) − |C|.

Either quantity can be negative. For z = (1−p)^h,

    p z b ≤ E[u + (1−z)a].                                   (2)

Scan H ∪ X in the original order. If w targets win then exactly
w+a sources lose, and E w ≥ p b since retained winners still win.
A source's loss is independent of the coins of all groups requiring
it. Their targets all come later. Thus at least z E[w+a] losing
sources in expectation are outside C.

For the opposite bound, start with C ∪ X and reinsert H − C in
scan order. Every losing source outside C still loses, since all
its original predecessors are present. Hence at most

    |H − C| − (r(H ∪ X) − r(C ∪ X)) = u + a

such sources exist. Combine the two bounds. Keeping the same
signed correction a on both sides is important.

If u ≤ e and |H|−r(H) ≤ f, use p = 1/(2h) and z ≥ 1/2 to get
(1). For the tree, use all depths together. Even for nested
selected nodes their maximal members are disjoint and tight,
so u ≤ e on the stated tests. For h = 1 optimising p in (2)
gives the sharper bound

    b ≤ (√e + √(e+f))².

Indeed minimise e/p + (e+f)/(1−p), taking a limit at zero if
needed. For any h and e = 0 the limit as p decreases to zero
gives h f, recovering the [rank quota bound](RANK_CUBE.md).
The linear height dependence is necessary. The nested windows
in the opening example give a chain of m eligible sets, with
m misses at unit discrepancy. To see the quota representation,
number jobs from outermost to innermost. A slot eligible for k
jobs can use precisely the first k jobs. For every k impose
capacity k on the slots eligible for at most k jobs. Sorting
selected slots by this count and assigning consecutive jobs
proves sufficiency.

[DependentCut.lean](../../LinearMatroid/DependentCut.lean) proves the
fixed-draw charge, the expected bound and retention of original
winners. The theorem `ReceiptCut.rankError` uses the exact finite
Bernoulli mass from [Repair.lean](../../LinearMatroid/Repair.lean)
and a union bound at rate 1/(2h). The sharper variable-rate
formula and its optimisation are written proofs.

## Implications for the comparison problem

All-subset rank distances are free to test. For a given M search
for a same-rank quota tree J of low h(2e+f). Solve J in
[linear comparisons](../heaps/DIRECT.md), then [repair](../repair/REPAIR_FRONTIER.md).
With P the double times triple logarithm of the input size,
this gives expected

    O(n + P h(2e+f))

comparisons on every order, without a minor-closure hypothesis.
The tree is chosen without inspecting weights. In the other
direction one can solve first, then test only the tight-node
unions and the realised nullity to obtain an error certificate.

A different use needs only a **partial** prediction. On disjoint
restrictions of an oriented matroid choose quota trees independently,
even of different ranks. Predict all their rejections as losers.
For tree i write bᵢ = 4hᵢeᵢ + 2hᵢfᵢ and let dᵢ be its nullity
on its full domain. A global winner survives restriction. Hence
the reversed-dual [noisy score](../certificates/NOISY.md) is at least

    Σᵢ (dᵢ − 96 bᵢ).

A linear positive score on every two-base instance suffices for
linear expected comparisons by applying this test in the reversed
dual of the desired instance. For both results the structural
search may be exponential. No universal existence claim for the
trees is proved here.

## Finite checks

Run `python3 -B scripts/check_rank_colours.py`. On 5,000 binary instances
with unrelated quotas this checks the layer construction, the
potential after each colour choice and (2) by enumerating the group
coins at three rational rates. There were 2,054 dependent predictions,
4,331 cases of unequal rank and 526 with overlapping prerequisites.
