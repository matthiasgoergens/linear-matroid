# Let the sample choose the order of the groups

In [nominee drift](NOMINEE_DRIFT.md) we choose the order of the
nomination groups before inspecting their coins. Use final deadlines
and even the **worst order after seeing every coin** gives at most
two expected misses per group, averaged across the groups.

## A geometric tail for any block of rows

Start at a release S and take any set G of remaining rows. Each row
in G is released independently with probability 2/3 to obtain T.
Write F for the free basis and xᵢ for the single new nominee.
For each i in G − T seek a different label in F(T) − F(S) strictly
cheaper than xᵢ(T). There is no lower price limit yet. Put

    D = max over z of (# remaining rows with xᵢ(T) ≤ z
                        − # new labels strictly cheaper than z),

including the empty cut. D is the minimum unmatched count. Assign
the cheapest available supply in increasing deadline order. Each
time a miss occurs, the deadline at that step witnesses at least
the cumulative number of misses. Conversely all positive deficits
are unavoidable.

**For every integer k ≥ 0 we have Pr[D ≥ k] ≤ 2⁻ᵏ.** Thus E D ≤ 1.
The rows can have different initial nominees.

Induct on the number of rows, taking k=0 separately. Expose the
coin of the cheapest current nominee first. If absent from the
release, its row adds at most one demand, so the residual deficit
must be at least k−1. If present, every remaining nominee moves
strictly above that winning price or was already dearer. Indeed
nominees never get cheaper and cannot already be winners. At any
cut witnessing a positive deficit, at least one remaining row has
deadline at or below the cut. So the new winner contributes supply
there, and the residual deficit must be at least k+1. Average

    (1/3) 2⁻⁽ᵏ⁻¹⁾ + (2/3) 2⁻⁽ᵏ⁺¹⁾ = 2⁻ᵏ.

The best cut can vary arbitrarily with the coins. The recurrence
also works with release probability p > 1/2 and base (1−p)/p.

## Process each group last in the analysis

Return to the initial nominee groups, starting at S. Draw all the
coins to obtain T. For each group G put L = T − G. Use the lemma
starting at L, conditional on the coins outside G. Let D_G be the
resulting shortfall. These experiments use the same T and their
supplies may overlap completely. Still E Σ D_G ≤ v, the number of
initial groups.

Now take **any** group order, with actual contexts R,R' as in the
earlier note. At every price cut the supply F(R') − F(R) has at
least as many labels below the cut as F(T) − F(L). Release the same
rows of G in the same internal order on both sides. Since R ⊆ L,
each new nominee on the first side is at least as cheap. Hence with
deadlines xᵢ(T) the actual group's misses are at most D_G. The
actual supplies are disjoint. Each supply price is at least the
initial common nominee. Discard matches using the v original
nominees, making the lower inequality strict. This proves

    E max over group orders (minimum unmatched with final deadlines)
      ≤ E Σ D_G + v ≤ 2v.

Thus the same [linear-comparison criterion](NOMINEE_DRIFT.md#what-would-settle-the-general-problem)
can use this maximum. The two tests have different strengths.
The earlier one permits the stricter local deadlines xᵢ(R').
Neither theorem permits arbitrary regrouping after the second sample.

[NomineeTail.lean](../../LinearMatroid/NomineeTail.lean) proves the
geometric tail directly for the event that **some** cut witnesses
the deficit, by reordering a product measure. It constructs the
required process from rank axioms, a prefix enumeration and an
independent contraction family, and proves the supply inequality
for moving a block earlier. The matching interpretation, averaging
over groups and application to the recursion are written proofs.
