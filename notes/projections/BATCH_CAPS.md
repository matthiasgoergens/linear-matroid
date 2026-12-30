# Constant overhead for screening by actual losses

[Sampling proposed winners](TARGET_SPONSOR.md) screens menus whose sampled labels can each activate two rows and revoke earlier suggestions.

Give each label an independent random depth limit at every call.
All retries of that call use the same sample. Descendants impose
their own limits as well. This resolves the interference term in
[the stack argument](BATCH_STACK.md) for the modified algorithm.

## The menu theorem

Minimise in strict price order, with public tie breaking. Put
ℓ = ceil(log₂(2n)). Give a menu of at most exp(Dn/ℓ) bases of an
arbitrary n-element matroid M. For a listed B and X ⊆ B, contract
B−X and run greedy on X and the outsiders E−B. Let d_B(X) count
the outsider winners.

For any fixed positive C,D,ε we can certify a subset W of the true
optimum in expected O(n) comparisons on each input with

    E |W| ≥ max { |X| : B listed, X ⊆ B, d_B(X) ≤ Cn/ℓ } − εn.

Use zero for the empty maximum. Neither the successful basis nor
X is supplied. Preparation of the menu is charged separately.
All structural work is free, including exponential search.

This removes the remaining growing divisor of [batch memory](BATCH_MEMORY.md).
The older [rank test](RELEASE_SCREEN.md#a-sufficient-condition-with-no-auxiliary-data)
charges the rank of all outsiders beating a replaceable row.
Here we pay for just those that **win**. For example with unit
rows e₁,…,eₖ,z and outsiders eᵢ+z over the binary field, put the
e rows first, then all outsiders, then z. All k outsiders beat
a replaceable row and are independent, but only one wins.

This does not give a general linear comparison algorithm yet.
For example on the [five-base test](../prediction/WIDE_CAP.md) it
would suffice to prepare menus with a linear expected maximum in
the display. That preparation remains open.

## A cover on one plan

Fix any initial contraction and sorted rows T spanning outsiders V.
Let P(y) be the rows cheaper than y and d the number of outsider
winners in greedy on T and V. A cover H consists of outsiders
such that y belongs to cl(H ∪ P(y)) for every y in V. Include
the current contraction in all spans. With H fixed, failure of
this test takes at most one comparison, against the last row of
the shortest sufficient prefix. A zero-length prefix is free.

At any depth limit J ≥ 1 the following procedure gives a cover
of expected size O(d), with an absolute constant independent of J.
Only the terminal solves need prices beyond these row tests.

Each nonterminal call at depth a draws for each label an absolute
cap a+L, independently across calls and labels. The length has tail

    t₀ = 1,       tᵢ = Pr(L ≥ i) = (1+2^(−i))/64     for i ≥ 1.

There is mass 1/64 at infinity. One may truncate well above J+1.
Imagine drawing caps even for unused labels. A label reaches depth
j on a path exactly if every earlier cap on that path is at least
j. All trials of a call therefore have the **same child array**.
For each child call the caps drawn inside it are fresh.

Use retry probability ρ = 1/262145. The root is at depth zero.

1. At depth J return the exact outsider winners, which cover by
   greedy. Otherwise begin with no added contractions.
2. Recursively solve the child array under the current contraction.
   Call the returned cover H. Scan the current array, ignoring
   contracted labels, and collect all failures against H in L'.
   Hold H fixed throughout this scan.
3. With probability ρ contract L' and repeat step 2, discarding H.
   Otherwise return all the call's failure batches together with H.

The retry coin is independent even on an empty batch. The tree is
almost surely finite. No member of the child array fails. Thus
previous contractions in this call do not remove any child label.
Coverage follows by restoring contractions and including each
failure. No assertion that every failure wins is needed.

## Retained calls

The root is retained. At each retained call retain the child of
its stopping trial. All batches of that call, including batches
before the stop, enter the answer. At depth j let S_j be the
expected total batch size of the retained call, and B_j the
expected number of current winners in those batches.

On restriction the outsider winner count cannot increase since T
spans and deleting competitors cannot eliminate winning rows.
On contracting a batch, remaining outsider losers still lose,
as all cheaper predecessors are still present or contracted.
Hence a retry drops the count by at least the number of winners
in the batch. Following the retained path gives

    Σ_{j<J} B_j ≤ d/ρ.                                          (1)

Indeed trial costs are determined before the retry coin. Ancestor
decisions to retain this call are independent of its execution.

## Promotion with a unique marker

Fix the public retry tree first, including its retained path.
This is legal since no coin depends on any batch. Take j+1 < J
and a label y failing at the retained depth-j call. Its absolute
caps along the retained path at depths 0 through j have minimum
**exactly j**. It reached j but was absent from the child array.

Change only y's caps on that path as follows.

* Find the first depth c ≤ j with cap j or j+1.
* Set this cap to j+1. Leave earlier caps alone.
* Independently redraw each later cap through j conditional on
  being at least j+2.

The new path has exactly one cap j+1 and all others at least j+2
through j. The unique marker recovers c. The use of j+1 in the
original search for c matters for this uniqueness.

For fixed y, take the original probability measure restricted to
the failure event, **without normalising**, and perform this
random transformation. The resulting measure is bounded by
32768 times the ordinary cap law. To see this, first drop the
failure condition except for the stated cap restrictions. For
m = j−c and a_i = t_i−t_{i+1}, the source cap costs at most

    (a_m + a_{m+1}) / a_{m+1} ≤ 251.

Originally each later cap was at least j. The ratio for redrawing
the suffix is therefore at most

    ∏_{i=0}^{m−1} t_i/t_{i+2} = t₀ t₁/(t_m t_{m+1}) ≤ 96.

This includes the empty product. The images for different c are
disjoint. There is no extra factor j, and no sum over possible
indices of the original failing trial.

## Where the first change occurs

Within the subtree rooted at the marker, y could not go deeper
than j+1 even before promotion. Every modified cap was at least
j and is now at least j+1. Other subtrees are untouched. Thus
the only possible array changes are **additions of y at depth
j+1**. Even a redraw that lowers a very high cap has no other
effect because of the marker above it.

Compare the runs in chronological order, ignoring blanks. Until
the first changed batch the only extra tests are of y at depth
j+1, and a passing test has no side effects. So the first change
must be an extra failure of y there. It must occur by the end of
the child of the original failing trial. Otherwise that child
would still return the old cover, which missed y and now must
cover it. This argument concerns the genuine local execution,
independent of how the common learner simulates it.

If the first change is in that very child, the new failure is a
**current winner**. The old output K covered its original input,
missed y, and included every earlier retry contraction of this
child. If y lost at the changed trial, substitute K and cheaper
rows for each cheaper active outsider in a span witness. This
would cover y, as in [reinsertion](BATCH_INSERTION.md#inserting-one-label).

Consequently every promoted label can be charged either to a
winning failure of the retained depth-(j+1) call, or to a failure
in a discarded call at depth j+1. In the latter case let a be the
depth at which its path first diverges from the retained path.
The branch is an earlier trial of the retained depth-a call, with
c ≤ a ≤ j. This includes an earlier trial at depth j itself.
In particular all retained caps of y at depths a+1 through j
must be at least j+2.

## The cost of discarded branches

Apply the density bound and now count under the **ordinary** law.
Fix a divergence depth a. Conditional on the public tree, any
failure in such a discarded branch is independent of the retained
caps at depths a+1 through j. The branch finished before those
calls and uses none of their caps. Drop all other marker conditions.
For each label the probability of the necessary suffix condition
is at most p^(j−a), where p = t₁ = 3/128. This is where the new
caps improve over a single globally shared sample stack.

Before imposing that condition, the expected total batch size at
depth j+1 over branches first discarded at a is exactly

    ρ (1−ρ)^(−(j+1−a)) S_{j+1}.

For a direct verification, sum over candidate paths to depth j+1
indexed by trial numbers. Require that the path is reached and
retained through depth a. Its depth-(j+1) call finishes before
the decisions on the enclosing trials at a,…,j. Those decisions
are independent of the call's batch size and the reach event.
For first discard at a we require just a retry there. For retention
we require stops at all j+1−a positions. Their probabilities give
the ratio. This calculation averages over the tree **after** the
independent suffix bound. It needs no independence between the
bills of different children.

Summing over a, the discarded charge before the density factor is
at most

    S_{j+1} ρ/(1−ρ) Σ_{m=0}^j (p/(1−ρ))^m ≤ 2 S_{j+1}/262144.

Each label contributes at most once to a retained call's batches.
The promotion bound can therefore be summed over labels, giving

    S_j ≤ 32768 B_{j+1} + S_{j+1}/4.                             (2)

## The last depth and shared comparison cost

For a fixed node at depth j conditional on the tree, the marginal
probability of reaching its array for each label is ∏_{i=1}^j t_i.
Conditional just on that array, the child array is an independent
t_{j+1}-thinning across labels by cancellation of these products.
This statement need not hold conditional on the private contraction.

All failures in this call win on individual insertion against the
child array and T over the **initial** contraction. Indeed the
child cover spans the cheaper members using its seeds and cheaper
rows. A failure therefore wins with current contractions, and
removing additional contractions preserves that win. Within a
call the batches are disjoint. Thus even the entire call costs at
most the size of one list depending only on the two arrays.

Conditional just on the parent array, scan in price order, exposing
child membership when an outsider escapes the earlier sampled span
with cheaper rows. Each exposed head wins in the sample, so there
are at most d. The expected number of tails is at most 64d, by
the thinning rate. These tails include the entire list above.
In particular S_{J−1} ≤ 64d. Summing (2) and using (1),

    E seeds ≤ d + (4/3)(64d + 32768d/ρ) = O(d).

For the comparison theorem take J = ceil(log₂(2ℓ)). Use the
[shared schedule and learner](BATCH_REBUILD.md#sharing-the-work)
with public caps on every ground label. The expected numbers of
calls and trials at depth j are at most 2^j and 2^(j+1). Each
array has expected size at most n p^j given the tree. Sort the
union of terminal arrays once with the common release sample.
The terminal union has expected size at most n(2p)^J ≤ n/ℓ.

Use learner discount 4^(−j). Expected visits are O(n) and the
expected cutoff sum is O(m) since 8p < 1, where m = Kn/ℓ is the
release sample size scale. The expected discounted failures on
a genuine benchmark are at most 64d Σ_j (2/4)^j, including all
discarded calls. This uses the list bound conditional on the
tree, with no conditioning on prior private results. The learner's
existing caps and Markov argument therefore apply.

Finally use [validation and amplification](BATCH_REBUILD.md#transfer-to-actual-winners)
on the same release sample. For the best fixed B,X take T equal
to the sampled part of X. Its outsider winner count is at most
d_B(X) by further contraction. Both the expected seed cost and
discounted hits are O(Cn/ℓ). Taking K sufficiently large gives
the claimed additive εn loss. The comparison bound is in
expectation for every fixed input.

## Verification scope

[Lean](../../LinearMatroid/BatchCaps.lean) checks the cap law
bounds, telescoping density estimate, marker uniqueness, suffix
implication and coefficient arithmetic. [The direct winner
lemma](../../LinearMatroid/BatchStack.lean) applies unchanged.
The coupling, expectation argument and transfer are written
proofs. [Replay checks](../../scripts/check_batch_caps.py) use
more frequent sampling and retries to exercise the two kinds
of first change and several divergence distances.
