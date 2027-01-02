# Guess each block, then see its exact answer

[Two forecasts at quarter rank](../sampling/QUARTER_FEEDBACK.md) apply the rule to a Karger sample and its survivors.

Suppose a client may ask for an exact minimum basis, see the answer
and use it to design the next question. Before each answer arrives,
it may offer a list of guesses. Can it predict just **one** answer
with nonnegligible probability?

For example split by price at the median. Give the client the exact
optimum on the cheaper half for free. Predict the other half in the
contraction, allowing 10% wrong membership bits. The same challenge
works in the opposite direction, giving the dearer answer first.
The client need never recognise when it succeeds.

Here is a general accounting rule. It uses a prior maximising the
cost of **exact** optimisation. This differs from the prediction
prior in [local record](LOCAL_RECORD.md). We do not assume its
marginal or expansion properties.

## The rule

Use strict orders, free structural computation and count comparisons.
Let R = R(N) be the worst optimal expected Las Vegas cost per label
through size N ≥ 2. There is a matroid on n ≤ N labels and one
prior on orders on which the following holds for every finite client.
The prior is public.

* Compare original labels adaptively at total expected cost C.
* Request exact optima on arbitrary matroids on subsets of the labels,
  in forward or reverse order. Requests can overlap and depend on
  all earlier exact replies and comparisons. Let V be expected total
  size, counting repetitions.
* Optionally before a reply, offer L ≥ 1 masks for its m labels.
  A hit means at least one has at most m/10 wrong membership bits
  against **that request**. Let H be the expected sum of m over
  hits. Let B be the expected sum of m log₂(2 + ln L) over forecast
  requests only. The client gets the exact reply even on misses.
* Assemble the global optimum correctly on every order. We relax
  this last condition below.

Then with an absolute constant K,

    R (n − V + H/48) ≤ K (C + B).                              (1)

In particular a partition into exact slices costs V = n, regardless
of their sizes or the order of exposure. An unforecast slice is
free in (1). The familiar [hard splits](../rivals/HARD_SPLITS.md)
give conditional information bounds. Here we price **successful
lossy lists with feedback**, including rare successes, without
requiring independence between any of the replies.

For the opening example C = O(n) and a list cap L on the second
half gives hit probability O(log(2 + ln L)/R). This applies to
either direction on the *same* prior. In particular a constant
probability of success with a constant list for every input would
prove linearity. The procedure may choose which half to see first.

## Simulation of a request

For each matroid use a worst-input optimal comparison tree distribution
as a black box at cost at most R per label. These distributions exist
by finite minimax. Prune repeated comparisons, and require every
deterministic tree to be correct on every order. For a matroid
attaining the record a minimax prior makes every such exact algorithm
cost at least nR in expectation. The simulator may depend on this
prior, but always returns the right basis, including off its support.

An unforecast request goes directly to the black box. For a forecast
request condition on the client's history just before its answer.
Do not expose private simulation details to the client.

1. Use [shared checks](SHARED_CHECKS.md) with additive tolerance
   1/100 and failure probability 1/4. Conditional on each hitting
   input, the selected mask has at most 11% errors with probability
   at least 3/4. Cost O(m log₂(2 + ln L)).
2. Run the sequential test below. On rejection use the ordinary
   black box on the whole request. On acceptance use
   [thinned repair](../repair/THINNED_SQUARE.md) with the selected
   mask, except at timeout where we already have the exact answer.
3. Return the exact basis. The distribution of the client's history
   is unchanged, even when later queries depend on every bit of this
   reply.

Thinned repair on a fixed mask with k wrong bits spends O(m)
expected comparisons outside its exact calls, whose expected total
size is at most (4m + 32k)/9. At conditional mean error at most
9m/64 this is at most 17m/18. It suffices to ensure that **accepted**
histories have this conditional guarantee, while each good input
has at least a half chance of acceptance. The ordinary black box
on rejected histories saves nothing and loses nothing.

### The test with two probability laws

Use the [cluster test](CLUSTER_TEST.md) with changed constants.
Start at 40 credits. Reject at nonpositive credit. At m checks
without rejection, sort the request and count it as accepted.
Otherwise accept if the posterior mean error fraction is at most
9/64. If it is higher, check one uniformly random label with
replacement. Agreement earns one credit and disagreement loses seven.
Use its entire cheaper set for the rank increment, costing at most
m comparisons. Recompute the posterior given the client history,
selection transcript and check agreement bits. Other details may be
ignored. On null histories use ordinary exact optimisation.

Under the prior, a continued step has mean increment at most
1 − 8(9/64) = −1/8. Final credit is at least −6. Thus at most 368
checks in expectation suffice. Probability of sorting is at most
368/m, so its m² comparison cap contributes O(m) in expectation.

On a fixed input and selected mask with error fraction at most 11%,
each check disagrees with probability at most 11%. For t = 49/50,

    t^(−7) ≤ 29/25,      (89/100)t + (11/100)(29/25) < 1.

Thus t raised to credit has nonincreasing expectation up to the
bounded stopping time. Rejection has probability at most t^40 < 1/2.
We need this assertion only on the prior support. Everything is
finite and a realised positive-mass history stays on support.

Multiplying 3/4, 1/2 and 1/18 gives a saving of 1/48 times the
hit mass. The three factors come from selection on hitting inputs,
acceptance on good selections, and savings **averaged over accepted
histories**. In particular no pointwise claim about the repair cost
on bad inputs slipping through the test is needed. Sum conditional
bills over all requests and compare with nR to prove (1).

## Approximate assembly and a decision criterion

Suppose the client instead returns an arbitrary global mask with e
expected wrong bits. No correctness guarantee is needed. For any
fixed 0 < p ≤ 1/2, one [square](../repair/SQUARE_REPAIR.md) on this
mask, with the ordinary black boxes for its four children, costs
O(n) comparisons plus expected volume at most

    D = 2pn + (2/p − 2)e.

Thus

    R (n − V + H/48 − D) ≤ K' (C + B + n).                    (2)

Optimising p gives D ≤ 4√(ne) for 0 < e ≤ n/4, and one can use
the full solver for larger e. For e = 0 take the limit p ↓ 0.
The constant in the single square's scan cost is uniform in p.
All claims concern expected comparisons, with no RAM guarantee.

In particular, it suffices on every prior to assemble a mask with
e = o(n), using C+B = O(n), V ≤ n+o(n) and H = Ω(n). This even
allows duplicate work if its volume is below the savings in (2).
The exact finite test is to obtain a uniform positive lower bound
on (n−V+H/48−D)/(C+B+n), using D = 0 for guaranteed exact assembly.
An exact linear solver wins with no requests. Conversely (2) on
the record prior bounds R. A finite ceiling only requires finitely
many instance sizes, so uniform asymptotic conditions suffice as
well. This is a reduction, with no general winning client yet.

## Seeing answers on both sides

For fixed blocks determined by a preparation costing C and giving
exact assembly, suppose the forecast for block i would like to see
d_i other block answers. The dependency sets and lists' size caps
are chosen before any answers. The predictions may be cyclic.
Give blocks independent continuous priorities and reveal their exact
answers in that order. Only forecast i if all its dependencies came
earlier. This happens with probability 1/(1+d_i), independently of
the hidden input conditional on the preparation, since the coins
are fresh. Hence in (1) we may use

    H = E Σ_i m_i 1_hit(i)/(1+d_i),

where hit(i) is evaluated with **all** requested side information.
The forecast overhead receives the same discount. Additional
comparisons private to a forecast can likewise be performed only
when it is attempted. This lets two sides use one another, and
boundedly many neighbours cost only a constant factor. It gives
no constant discount for unrestricted dependence on every other
block as the block count grows.

[Lean](../../LinearMatroid/Feedback.lean) verifies the two-law test
bounds for finite rational trees, the savings from the conditional
repair inequality, summation on adaptive trees of mass-weighted
charges and the record inequality given the simulation bill.
The minimax argument, probability conditioning, construction of the
client simulation and cyclic scheduling are written proofs.
