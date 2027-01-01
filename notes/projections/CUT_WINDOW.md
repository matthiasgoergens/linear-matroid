# Bracket the active part of two price orders

[Global and local windows](../repair/GUARD_WINDOWS.md) matches this bound simultaneously over all choices of the two bases.

For two disjoint bases B,C of size q ≥ 1, write Bᵢ and Cⱼ for their
cheap prefixes. The lists themselves are unsorted. Put

    Xᵢ = Bᵢ ∪ C_{q−i},      dᵢ = q − rank(Xᵢ).

Let m count B labels among the globally cheapest q, with ties
broken publicly. Thus Xₘ is the selection forecast. Its exact
miss count is dₘ. A different endpoint can tell us which part
of the input is worth solving separately.

**Theorem.** With the [general solver](../general/FUTURE_TREES.md)
rate L ≥ 2 of order (1+log* q) log₂(2+2 log* q), set
P = L ⌈1+log₂ L⌉, using integer L. Exact optimisation takes expected

    O(q + min_{0 ≤ i ≤ m ≤ j ≤ q} [ L(j−i) + P(dᵢ+dⱼ) ])

comparisons. No endpoints, prefix orders or error bounds are
supplied. As usual, unweighted rank tests are free. The bound
interpolates between ordinary mask repair at i=j=m and solving the
whole instance at i=0, j=q. For instance a bracket of width O(q/L)
with total endpoint defect O(q/P) suffices for linear comparisons.
[Maximum overlap](MAX_OVERLAP.md) explains why one should look near
the actual cutoff.

## Two endpoint tests

At the left endpoint i, provisionally accept Bᵢ and reject the
members of C outside C_{q−i}. Every accepted label has all its
predecessors in Xᵢ because i ≤ m. A global loss there is thus a
loss on Xᵢ, of which there are dᵢ. Every rejected label has all
of Xᵢ before it. At most dᵢ further rank gains are available
after Xᵢ, even if the rejected labels are interspersed with
other labels. This costs at most 2dᵢ wrong decisions.

Exchange the roles for the right endpoint j. The two tests agree
and leave just

    Bⱼ − Bᵢ    and    C_{q−i} − C_{q−j}

undecided. Contract all accepted labels, delete the rejected labels
and solve this minor of size 2(j−i). If both defects vanish the
two displayed sets are bases in the minor and the result is exact.

In general lift the minor answer by setting the frozen bits as
predicted. For the analysis freeze the correct ones first, preserving
every other decision. Each remaining freeze changes at most one
other greedy bit by persistence and rank. This holds even for a
loop contraction or coloop deletion. Thus the lifted mask has
symmetric difference at most 4(dᵢ+dⱼ) from the optimum. Apply
[mask repair](../repair/SAMPLE_POTENTIAL.md). This gives the
displayed cost for known endpoints. The mask can be dependent.

## Finding the bracket without sorting

Select the cheapest q globally in linear comparisons. Optimise
the left and right scores independently. In either direction let
u be the nonnegative distance from m and d(u) the corresponding
defect. We need a constant-factor approximation to

    min_u [Lu + P d(u)].

The defect is 1-Lipschitz since each step exchanges one element.
Prepare the two lists of changes in shells of distances
[1,2), [2,4), [4,8), …, clipping the last shell. For example,
to go left we remove B labels in decreasing order from Bₘ and
add C labels in increasing order from outside C_{q−m}.
Creating all shell sets costs O(q) comparisons by selecting the
largest boundary first and recursing only on the smaller distances.
After a possibly clipped first split the remaining sizes decrease
geometrically. No internal shell order is needed yet.

Start with the score at zero. Visit shells in increasing order of
their lower boundary b. Stop when Lb is at least the best score
known. Inside a visited shell test distances starting at b with
spacing

    max(1, floor(bL/P)).

Obtain just these prefixes by repeated median selection among
the requested boundaries on both lists, taking O(b log₂(2+P/L))
comparisons. There are O(1+P/L) boundaries even when the spacing
is one. If the optimum is in this shell, rounding down costs at
most bL in the defect term (zero for spacing one), at most the
optimum score. Skipped shells cannot improve the stopping score.

The shell costs sum geometrically. Each visited b satisfies Lb
at most twice the optimum, since before reaching its shell the
optimal distance itself is at least b, and afterwards we already
have a two-approximation. As log₂(2+P/L) = O(L), search stays
within the claimed bound. If the score starts at zero nothing
further is required.

[Lean](../../LinearMatroid/CutWindow.lean) proves both endpoint
charges from the rank axioms, including the predecessor conditions
as hypotheses. The search and repair composition are written proofs.
