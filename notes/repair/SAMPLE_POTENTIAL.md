# What a sample and its survivors conserve

[Confidence repair](CONFIDENCE_REPAIR.md) uses individual error probabilities and charges the log loss of each bit.

[Arrival volume](../sampling/ARRIVAL_VOLUME.md) gives a matching sampling bill on arbitrary matroids under full terminal charges.

[Short lists](RANK_LIST.md) bypass the sample-only obstruction for
rank r if a list of O(r) labels can catch any fixed positive fraction
of the winners. The new recursion splits the sampled solve by rank.

A single prediction on an arbitrary matroid can be repaired more cheaply
when its error is intermediate. There is a matching obstruction to
improving the analysis by choosing better sample sizes alone. It already
appears in ordinary selection, where a different algorithm is linear.

## Stop at the density of errors

Suppose the exact terminal solver costs expected O(mL) comparisons
on every m-label minor, L ≥ 2, with structural computation free.
For an arbitrary mask on n labels at symmetric difference k from
the true greedy basis, we can recover that basis exactly in expected

    O(n + kL (1 + log₂ min(L,n/k)))

comparisons on every order. Interpret the second term as zero at k = 0.
Use L = O(H log₂²(2H)) from [FLOOD](../general/FLOOD.md), H = 1 + log* n.
For instance at k about n/√log₂ L the old single-prediction bound
capped by the terminal solver was O(nL). The new bound there is
O(nL (1 + log₂ log₂ L)/√log₂ L).

In the [four-corner calculation](REPAIR_FRONTIER.md#a-black-box-repair-calculation)
the cost at height h in constant units is at most

    (2 + L/D_h)n + 24 (2^h − 1)Lk,      D_h = 2^(2^h).

Take the least h with D_h ≥ min(L,n/k). Then nL/D_h ≤ n + Lk,
and 2^h ≤ 1 + 2 log₂ min(L,n/k). If k is unknown, try upper bounds
starting at n/(L(1 + log₂ L)), doubling through n with a final cap.
For each guess g use its height and stop the trial after a sufficiently
large constant times n + gL(1 + log₂ min(L,n/g)) comparisons. Keep
retrying at n if needed. Completed runs are exact for every guess.

Here are details of the budget search. The charge g(1 + log₂ min(L,n/g))
is within absolute constant factors of g(2 + log₂ min(L,n/g)), which
increases by a factor between 4/3 and 2 on every full doubling. The
first budget is O(n), with its variable part already of order n.
Thus the budgets through the first adequate guess sum to the claimed
order. From there every fresh attempt fails with probability at most
1/4 by Markov, while budgets computed with the second expression
grow by at most two. This also covers k = 0.

## An obstruction with adaptive sample sizes

Consider exactly the following accounting experiment. Take the
uniform matroid of rank k on n ≥ k labels and predict the empty set.
In [square repair](SQUARE_REPAIR.md#four-corners) with that mask
passed down unchanged, the horizontal arrows release nothing, so
their targets are already solved. At a node
on m > k labels one may

* finish at charge Lm, or
* pay m, choose **any** sample size s in [0,m], solve a uniform
  random s-subset, and solve the survivors of the cheaper-span filter.

A node of size at most k is free. Choices can depend on the entire
past, even the weight order, provided the sample conditional on s and
the past is uniform. This includes independent Bernoulli sampling.
No restriction on the stopping depth is needed.

For k ≥ L the expected bill on **every order** is at least

    (n + Lk ln(n/k))/2      when n > k.

In particular at n = kL with L integral, even these adaptive choices
cannot save the log L in the previous repair accounting. This says
nothing against median selection. It prices each nontrivial terminal
solve at the full black-box rate and requires the two specified children.
Changing masks, sharing comparisons between nodes or recognising a
cheap terminal family can escape it.

## A harmonic identity

Let H_j be the jth harmonic number, H_0 = 0. Measure a problem by

    P(m) = k (H_{m−1} − H_{k−1})    for m ≥ k,

and zero below k. If s < k, all m labels survive. Otherwise the
survivors are exactly the prefix ending at position V of the kth
sampled label, including that label. Then

    E H_{V−1} = H_{k−1} + H_m − H_s.

To see this, begin with s marked positions and insert the other
m−s unmarked positions one at a time at uniform random gaps. This
gives a uniform set of marks by symmetry, or by deleting the last
insertion in reverse. At length j with kth mark at v, exactly v
of j+1 gaps shift the mark by one. The harmonic increment when it
moves is 1/v, so the conditional drift is exactly 1/(j+1), independent
of v. Summing proves the identity. Thus for s ≥ k,

    P(m) − P(s) − E P(V) = k(1/s − 1/m) ≤ 1.

Multiply by L. Each split can pay this loss since m ≥ k ≥ L.
At a terminal node P(m) ≤ m by bounding each summand by one after
scaling. Summing over the tree gives expected charge at least LP(n).
For an unbounded tree first truncate after a fixed number of split
decisions. If the expected charge is finite, expected split count
is finite. Pending potential tends to zero in expectation since it
is bounded by Ln times one plus the total split count and vanishes
at completion. The root also costs at least n, and P(n) ≥ k ln(n/k)
by integration. Averaging the two bounds proves the assertion.

The stronger identity for the expected loss explains the repeated
errors. Except for the small correction k(1/s − 1/m), the log of the
number of competitors per winning slot is divided between the children.
An estimate on the errors of the parent alone misses this work.

[Lean](../../LinearMatroid/SamplePotential.lean) checks the exact harmonic
drift summed over the full insertion tree and the split inequality
after clearing denominators. Take U divisible by 1 through n, use
P scaled by U, and K = kU. The sampling interpretation, stopping
argument and upper bound are written proofs.
