# Pay for completed searches only

[Counting expensive subsequences](SWING_BANDS.md) gives exact
expected linear comparisons when local switch densities decay as
an inverse power greater than one of the logarithm of block size.

The [insertion algorithm](SWING_INSERT.md) can tolerate hidden
exceptions much more cheaply than sorting them. We can even recognise
a useful fraction without knowing which labels are useful.

Fix an arbitrary comparison transcript P on a matroid of size n ≥ 1.
Use strict priorities. Let σ(W) be the largest size of a switchable
subset of W in the **full** instance, zero if there is none. For an
unknown set G of g labels, read just G in its actual sorted order.
For each dyadic t ≤ g partition this list into consecutive blocks of
size t, clipping the last. Suppose

    Σ_blocks W σ(W) ≤ A g / t^δ,                 (1)

where A ≥ 1 and 0 < δ ≤ 1. Allow G empty. Write q = n−g. The labels
outside G may be interleaved arbitrarily. Put H(n) = 1+log* n and
L(n) = ceil(H(n) log₂²(2H(n))).

**Exact result on one input.** There is a single Las Vegas algorithm
using expected additional comparisons

    Oδ(n log₂(2A) + q L(n)).

The algorithm knows none of G, q, A, δ or the blocks. The bound holds
for every choice on each input. In particular O(n/L(n)) hidden
exceptions are free at fixed A and δ. No promise on minors is needed.

**Partial result for the general problem.** If on every minor we can
prepare P in expected linear comparisons with E g ≥ ρn for fixed
positive ρ, A, δ as above, exact optimisation takes expected linear
comparisons. We need no designation of G. A preparation need only
leave such a subsequence somewhere in the actual order. This changes
the [earlier local criterion](../lower-bounds/SWING_COST.md) from cliques of
fixed-size switches to actual simultaneous switches.

## Screen by distance before searching

Choose an integer price λ ≥ 1. Run the two tests of
[SWING_INSERT](SWING_INSERT.md) on each arrival in a fresh uniform
permutation. As there, success certifies global membership immediately.
On failure we have at most four fingers in the sorted retained list S,
the two failed thresholds when present and both ends. Number gaps by
the number of anchors passed. A threshold at index i (one-based)
gives finger i. Let f be the minimum absolute distance in gaps from
these fingers to the true insertion gap. Define the unknown score

    c = ceil(log₂(1+f)).

For the moment pretend we can admit x with probability λ/(λ+c).
On admission find the gap by parallel exponential searches and insert.
Otherwise leave S unchanged and set x aside. Never remove anchors.

Here is how to implement this. Independently draw K with

    Pr[K ≥ i] = λ/(λ+i)

up to ceil(log₂(1+n)), putting all remaining mass at that cap.
For example continue at i with probability (λ+i)/(λ+i+1), starting
at zero. This uses no comparisons. Test whether the gap is within
2^K−1 of any finger. Each interval test costs at most two comparisons
against S. Admit exactly on success. **Still search exponentially**
on admission, so a very large draw never forces a long search.
This costs O(1) per arrival plus O(c) per admitted label.

Conditional on the entire past, input and next arrival after failed
tests, the two expected bills agree exactly,

    λ Pr[set aside] = E[c 1_admit] = λc/(λ+c) ≤ λ.      (2)

Thus all arrivals outside G cost at most qλ in expected scores and
at most q omissions. For G we need only control scores actually
admitted. A search that was started and abandoned after many
comparisons would invalidate this accounting.

## Interleaving and selection bias

For a dyadic t ≤ n take blocks in the full true order. Intersect
with G. The sum of σ on these intersections is at most

    2 sqrt(A) n / t^(δ/2).                              (3)

Indeed for t ≤ g overlay their boundaries on the t-blocks of G.
A G-block W split into k nonempty pieces contributes at most
min(t,k σ(W)) ≤ sqrt(t k σ(W)), by heredity. Summing uses
Cauchy–Schwarz, (1), and Σ k ≤ 4n/t. This bounds the desired sum
because σ is subadditive under union. For t > g, the contribution
is at most g, which alone need not suffice. Instead apply (1) at
the largest dyadic scale u ≤ g. There are at most two G-blocks
and at most two intersecting pieces per full block from these.
For clarity, the same overlay estimate with u in place of t for
the G-blocks gives

    Σ k ≤ 2 + n/t ≤ 3n/t,
    Σ σ ≤ sqrt(3 A u^(1−δ) g n/t) ≤ 2 sqrt(A) n / t^(δ/2).

The empty case is immediate.

In any set V of labels, d(V,x) is the shortest contiguous block of V
containing a rule naming x, default |V|. On admission V = S plus x
and f ≤ d(V,x), by the tightest-threshold argument. For **every** V
the number of x in V ∩ G with d(V,x) > t is bounded by (3).
Such labels in a full block have no rule inside its intersection
with V and hence form a switchable set. With β = δ/4, summing dyadic
tails gives

    Σ_{x in V ∩ G} d(V,x)^β ≤ Cδ sqrt(A) n.

Indeed the band t < d ≤ 2t contributes at most
2 sqrt(A) n (2t)^β / t^(δ/2). This series converges.

Fix a mask R of retained labels in advance. Read all n arrivals
backwards. At remaining set X give the deletion of x multiplier
d(X ∩ R,x)^β if x belongs to R ∩ G and one otherwise. The conditional
mean at size j is at most C'δ sqrt(A) n/j. Thus the product has mean
at most (C'δ sqrt(A) n)^n/n!. Sum over all 2^n masks. On any run
the actual retained set is one of them, and its inclusive prefixes
are precisely the sets used at admissions. This is true even with
the extra random decisions. Jensen's inequality and n^n/n! ≤ 3^n
give an expected sum of admitted good scores Oδ(n log₂(2A)).

Consequently with Q the set of omitted labels,

    E comparisons so far ≤ Oδ(n log₂(2A) + λ q),
    E |Q ∩ G| ≤ Oδ(n log₂(2A)/λ).                       (4)

The second line is important when the bad labels are a majority.

## Two ways to finish

For the exact result use λ = L(n). Contract certified winners and
delete certified losers. Scan the sorted anchors once with Q deleted
and once with Q contracted. Agreeing decisions are certain and at
most |Q| anchors differ by the rank difference bound. Solve the
remaining minor of at most 2|Q| labels by [FLOOD](../general/FLOOD.md), using
O(|Q| L(n)) expected comparisons. Equation (4) pays for this.

For the partial result choose a sufficiently large **constant** λ so
that expected good omissions are at most ρn/4. After fixing certified
decisions use the [chain sandwich](../entropy/CHAIN_SANDWICH.md) on S with the
omissions as outsiders and b ≥ 12/ρ. This leaves at most ρn/4
anchors unresolved. Thus at least ρn/2 decisions are certified in
expectation, regardless of which labels were good. If necessary
settle a single label on a no-progress run by comparing it to every
other label. Recurse in the resulting minor. The expected total
volume is at most 2n/ρ. Producing P with the stated property for
general matroids remains open.

## Formal scope

[SwingBudget.lean](../../LinearMatroid/SwingBudget.lean) proves the ticket
law, exact payment identity, cap and backwards moment bound summed
over masks with a fixed bound on total multiplier mass. The latter
uses integer weights (round positive real multipliers up, costing at
most one extra unit per label). The geometry, expected cost and
composition with the other solvers above are written proofs.

[Small-instance tests](../../scripts/check_swing_insert.py) enumerate reachable
admission and omission paths on twelve binary instances, compare
the sandwich and residual greedy answer to direct greedy, and check
the gap endpoint tests and payment identity with exact rational
probabilities for λ = 1, 3. They use greedy as the residual solver,
so they test the reduction independently of FLOOD.
