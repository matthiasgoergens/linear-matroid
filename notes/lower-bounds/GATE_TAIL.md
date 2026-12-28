# One unrestricted set per win

[One-sided short proofs after any transcript](MARK_LEVELS.md) suffice
for noisy recovery with no overlap restriction. For the general conjecture
it would suffice to expose constant-length proofs for a positive fraction
of winners in expectation using expected linear comparisons.

[Probing a cell after its first failure](CELL_GATE.md) lets different
claims use different intervals of the same unsorted list.

Suppose I tell you that some cocircuit through x has all its other
elements dearer than x. That proves x wins. Now suppose I only give
you a list of n sets for the whole matroid. One of the sets covers
all but three of those other elements and contains at most two
elements cheaper than x. I don't say which set, which three exceptions,
or even which targets have this property.

**We can include every such x and at most εn losers, in expected
linear comparisons.** The sets may overlap arbitrarily. Even a single
set can be useful at many different thresholds. The trick is to
separate the parts of the proof we test first from the parts we
charge for failure.

## The general rule

Minimise in a strict order on E, with n labels. We may already have
a transcript P. Let S(x) be the known strict successors of x. Supply
two families of O(n) subsets of E, called gates and blocks. A claim
for x names one gate G and at most d block IDs. Use the empty gate
if needed. All named sets exclude x. Put

    F = {x} ∪ S(x) ∪ G ∪ ⋃ named blocks.

Require x to raise rank over E − F. Equivalently F contains a cocircuit
through x. Indeed one can extend a basis of E − F together with x to
a basis and take the fundamental cocircuit of x. Conversely the
complement of a cocircuit through x does not span x.

The claim passes if every named set consists entirely of labels dearer
than x. Then all earlier labels lie outside F, so greedy takes x.
Use any number of claims, for instance all those passing the rank
test. The lists can be chosen after seeing P. All structural work
is free in the comparison model.

Let D(y) count the block IDs containing y. **Ignore gates in D.**
For constants d,D ≥ 1 and 0 < ε < 1, suppose at most εn/4 labels have
D(y) > D. In particular linear total block size suffices by choosing D
large enough. In expected O(n) additional comparisons on every order
we return W with

* every target having a passing claim included,
* at most εn losers included.

The accuracy guarantee holds for every run. The expectation only
pays for [batched extrema](../../THEORY.md#verification-and-sampling).
There is no dependence on the length of P.

## Try the gate first

Compute all gate and block minima together, using infinity for an
empty set. Take q = ε/(16D) and t = ceil(q^(-d)). Run t rounds
simultaneously for all undecided targets.

1. If no claim remains for x, omit x. Otherwise choose a remaining
   claim with **largest gate minimum**. If even this minimum is
   cheaper than x, omit x.
2. Test the block minima of that claim against x. If all pass,
   include x as a certified winner.
3. Otherwise strike every claim naming **any** failed block ID
   in its block list. Leave gate occurrences alone.

Include every target still undecided after t rounds, even if its
last strike emptied the list. No passing claim can be struck.
Each round uses one batch of at most n set maxima on at most n
distinct finite keys, followed by at most (d+1)n comparisons.
Equal minima refer to the same key. No order of the gates is needed.

## How many losers can time out?

Fix the run. For a loser x included in W, each round i gave a
nonempty set H(x,i) of at most d failed block IDs. These sets are
pairwise disjoint **as sets of IDs**, even if their blocks overlap.

In a thought experiment mark each block independently with probability
q and delete the union of marked blocks. If x survives and all the IDs
of any one H(x,i) are marked, x wins in the restriction. Indeed every
earlier element in that round's F belonged to a failed block since
the gate passed. The rank test therefore applies to the surviving
prefix. Survival is independent of these trials since the named
blocks all exclude x.

Every surviving original winner stays a winner. Rank cannot increase,
so the number of new winners is bounded by the number of deleted
original winners. Taking expectations gives, for original basis B,

    ∑_{x ∈ W − B} (1−q)^D(x) [1 − ∏ᵢ (1−q^|H(x,i)|)]
        ≤ ∑_{y ∈ B} [1 − (1−q)^D(y)].

No independence across targets was assumed. Each low-incidence term
on the left is at least (1−Dq)(1−exp(−1)) > 1/2. With h exceptional
labels the right side is at most qDn+h. Thus at most
h+2(qDn+h) ≤ εn losers were included.

## Using the rule

**Imperfect sets.** For the opening example compute the four smallest
members of each supplied set, or all if smaller, by four successive
batches of minima. Offer as gates all versions with zero through three
smallest members removed, stopping at the empty set. Use singleton
blocks. For the promised x, trim exactly the members at or below x,
including x if present. This loses no other member of the witnessing
cocircuit. The at most three missing members can now be named as
blocks. The same proof works for any fixed two error budgets, and
known successors need no coverage.

**Short proofs.** Use principal upsets in P as sets. A single endpoint
can then account for an arbitrarily large upset, regardless of how
many other upsets reach the same labels. Only the remaining endpoints
need satisfy the incidence bound. Their roles can vary by claim,
provided the family used as blocks meets the bound. This complements
[cone deletion](CONE_DELETION.md), which also allows grouping endpoints
into chains. The present rule misses no passing claim.

**The grid in [the prefix example](PREFIX_NET.md).** Use the complement
of the displayed identity basis as one common gate, with no blocks.
Every identity label passes on the stated order. This bypasses the many
disjoint cuts without reducing their number. It does rely on having
that particular basis available as a good guess.

**A sufficient preparation for arbitrary matroids.** On every input
supplied as two disjoint bases, find such families in expected linear
comparisons with at least δn targets having passing claims in expectation,
for fixed δ > 0. Taking ε = δ/192 gives expected score
E[|W| − 96 |W − B|] ≥ δn/2, enough for [noisy repair](../certificates/NOISY.md).
Even the imperfect-set version would suffice. We do not know how to
prepare these sets in general.

## Also allowing sorted lists

Allow each target to have k known sorted lists of other labels, for
constant k. Each claim may additionally require arbitrary members of
those lists to be dearer than x and include them in F. We can retain
the loser bound while missing at most ηn covered targets for any
constant η > 0.

After computing minima compress each claim to its finite minima and
the earliest required member of each list, at most k+d+1 keys.
For every completion record a blank for targets without a passing
claim and one passing claim otherwise. Choose by minimum sum of
distinct key prices, powers of two with the dearest key costing one.
Fix a public representative for equal key sets. Every passing claim
beats every failing one, so this minimises over the whole menu at
each nonblank target.

By the [histogram argument](CHAIN_CLAIMS.md#how-to-count-the-possibilities)
there are only exp(O(n)) records. The blank mask and combined key
multiplicities determine the record, since changing any choices at
the same mask strictly increases total price in the first order.
The multiplicities sum to at most (k+d+1)n.

Use the [row lemma](../prices/CHAIN_PROBE.md#the-row-lemma) on at most kn rows,
forecasting the earliest required position per list from each record.
In O(n) comparisons at most ηn rows of the actual record remain
unresolved. Retain only claims with all sorted requirements certified.
At most ηn covered targets lose their chosen witness. The certified
requirements now belong to S(x), so apply the gate rule unchanged.
With no blocks, one round gives only certified positives, even for
arbitrary menus without a matroid if the goal is just to find passing
claims.

## Checks

[Lean](../../LinearMatroid/GateTail.lean) proves preservation of passing
claims, disjoint failed trials and promotion after deletion, assuming
the gate choice and block tests meet their specifications.
[The underlying charge](../../LinearMatroid/ConeDeletion.lean) is also
formalised. The probability calculation, comparison count and extensions
above are mathematical proofs. [The binary tests](../../scripts/check_gate_tail.py)
use direct extrema and exercise overlapping blocks and shared deletions.
