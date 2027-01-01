# How much do near-independent sample answers reveal?

[The residual order theorem](FILTER_ORDERS.md) gives an exact basis-pair test for nonadaptive reports and characterises every realised adaptive transcript.

The [exact filtering law](FILTER_LAW.md) lets us optimise the sample
rank and size before comparing prices. Could we get much further by
repeatedly taking specially chosen bases, or nearly independent sets,
and using **all** single or pair insertions? There is a limitation
even with both polarities, arbitrary overlaps and adaptation.

## A report model

Start with any n-label matroid M and strict order. We embed it on
N = 17n labels. Give an algorithm the entire unweighted construction.
A round chooses m ≥ 1 samples in parallel. Each sample S can use the
primal or the reversed dual, with nullity at most h in that polarity.
For each sample give the algorithm the exact greedy answer on

    every subset of S together with any b or fewer other labels.

Here b ≥ 1. This includes the ordinary Karger filter, every displaced
winner and indeed every augmented answer, including all two-element
extensions for b ≥ 2. The algorithm can see all reports before
designing the next round. Allow different m,h,b in different rounds.
Charge the round

    h + b + ceil(log₂(2m)) + 3.

There are no internal comparison traces or other price queries.
In fact we will give away some additional extreme labels in sorted
order in every round.

**Theorem.** For any policy of total charge o(n), with probability
1−exp(−Ω(n)) over the padding and the policy coins, its entire
transcript is identical **simultaneously for all orders of M**.
The optimum restricted to M is exactly the original optimum.
Thus the reports alone cannot even distinguish two prescribed core
orders giving different answers with constant advantage. The
statement holds for a worst-case budget, including a path-dependent
schedule subject to that budget. It gives Ω(n) expected charge for
bounded-error distinction by truncation.

In particular, with polynomially many bases in each round and
bounded augmentations, Ω(n/log n) rounds are necessary in this
model. With a constant number per round the bound is Ω(n). Even
a menu of exp(o(n)) samples and h,b = o(n) in one round can reveal
nothing about the core. Prior knowledge of the public pools is free.

This concerns the *reports*. A single linear comparison selection
in each padding pool exposes exactly the sets the construction hides.
The result suggests preserving internal comparisons and deliberately
looking for price thresholds when a sample filter stalls. It is not
a lower bound for unrestricted comparison algorithms.

## Two uniform pools

Put k = 4n. Take the ordered [free product](../structure/SHARED_PADDING.md#the-construction)

    U(k,2k) on A,   M on E,   U(k,2k) on C.

For a set containing a labels of A, x core labels of core rank u,
and c labels of C, the rank is

    min(a+x+c, k+u+c, 2k+r),                  r = rank(M).

This follows by expanding the two free product minima. Dualising
swaps A and C and replaces M by its dual. Every set of at most k
labels is independent and coindependent. If M splits into two bases,
so does this matroid, adding half of each pool to each basis.

Choose independent uniform permutations of A and C. Alternate their
first k positions in a fixed pattern, then put all of E in the
original order, then alternate the remaining k positions. The first
2k labels are independent. While scanning E the rank is 2k+u,
so all decisions there are precisely those of M. Every remaining
padding label loses. Reading backwards in the dual gives the same
setup with swapped pools. The pool permutations are independent of
the core prices.

## When a batch can be answered without seeing the middle

At all times reveal equally many positions from each end of each
pool. For a primal sample call the expensive end its tail. For
a dual sample the cheap end in original prices is its tail. Give
all these positions and identities to the policy. While the number
revealed per end is at most k/8 the core remains between the ends.

Fix one batch. For each sample and each pool contributing more than
k/2 labels to it, require h+b of those labels in the **new** tail
positions of that pool. Suppose these requirements are met and
n+b ≤ k/2, as holds eventually under the budget. In the polarity
of one sample, write a,x,u,c as above, swapping the pools if needed.
The nullity bound gives

    a+x ≤ k+u+h,       a+x+c ≤ 2k+r+h.

Remove its whole revealed tail, leaving counts a',x,u,c'. Then

    a'+x+b ≤ k+u,      a'+x+c'+b ≤ 2k+r.

For the first inequality either a ≤ k/2 or the first pool lost
at least h+b. For the second either a,c ≤ k/2 or one of the pools
lost at least h+b. The rank formula now shows that even adding
any b labels preserves independence, since core rank cannot fall.

Hence in every requested restriction all labels before the tail
win. After that the remaining order is known and greedy sees just
a known set of predecessors followed by the sorted tail. The answer
does not depend on a single unrevealed position. This covers all
subsets and all augmentations at once, without a union bound over
them. Later price information cannot change earlier reports.

## How far must we expose?

Condition on the entire history, including the policy coins. Generate
fresh positions only when needed. Since earlier responses are functions
of exposed positions, each unexposed pool order is still uniform.
Expose in blocks of 32 positions per end per pool until every current
requirement holds. Stop with failure if another block would pass k/8.
Write B = floor(k/256) for the total available blocks.

For a large pool part of a fixed sample, at every new tail position
at least k/2−2(k/8) = k/4 of its labels remain among at most 2k
possibilities. Thus the conditional hit probability is at least 1/8.
Each draw multiplies the conditional expectation of 2^(−hits) by
at most 15/16. After j blocks, the probability of too few hits is at
most 2^(h+b) (15/16)^(32j) ≤ 2^(h+b−2j). Here we may pre-generate
the available positions even if we stop early. A union bound over
at most 2m requirements gives

    Pr[T > j | past] ≤ 2^(a−2j),      a = h+b+ceil(log₂(2m)),

where T counts blocks used this round, charging one extra block
on failure. The estimate holds through the last available block
and beyond that the probability is zero. Consequently

    E[2^T | past] = 1 + Σ_{j≥0} 2^j Pr[T > j | past] ≤ 2^(a+2).

Iterate conditional expectations, charging zero after stopping.
For total budget L, the probability of failure is at most
2^(L−B−1), since failure spends B+1 blocks. On success the answers
are valid for every core order with the same revealed ends. Running
the simulation with common coins proves the theorem. For example,
with a core of independent pairs and independent fair orientations,
each core membership remains a fair coin conditional on any successful
simulated transcript.

## Allowing direct comparisons and advice

Fix any q-bit string as a script for additional answers interspersed
with the reports. For that script the same bound applies, stopping
any illegal branch. A union bound over scripts gives probability
at most 2^(q+L−B−1) that **any** script needs the middle. In
particular q may count direct comparisons or arbitrary advice bits.
On successful padding the reports can react to such bits, but are
functions of them and the padding alone.

For an even n take n/2 core pairs with independent fair orientations.
With the padding and coins fixed on this good event, at most 2^q
different guesses are possible. Success in recovering all core
memberships therefore has probability at most

    2^(q−n/2) + 2^(q+L−B−1).

This argument permits using comparison outcomes to choose the
samples, including learning them inside the sample solver. It charges
every such observed bit. It leaves the linear-comparison goal open.

[Lean](../../LinearMatroid/FilterPadding.lean) proves the core and dual
rank arithmetic, both margins after trimming, arbitrary augmentation,
the conditional hit bound and the one-draw moment inequality. The
adaptive transcript and probability arguments are written proofs.
