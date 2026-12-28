# Learning all the splits up to each label's stopping time

A label can leave the computation after its first split while the
remaining labels continue for many levels. Paying for its full path
could cost far more than the information in the splits we actually
use. This note gives an entropy bound for exactly that situation.

**Update.** [Discounting completed paths](../general/SPLIT_CODE.md#discount-a-completed-path-once)
gives a deterministic per-transcript bound using only counting.
For the version with ordinary comparisons here one may give each
answer string of length c conditional weight 2^(-c) given T.
These strings are prefix-free for fixed T since the client is
deterministic and T supplies all branch answers.

## Path lemma

Fix a known binary search tree of intervals on a line. Internal
boundaries are keys available for comparison, and the convention
for equality is fixed. Each label starts at the root. A client can
request the next branch of any label, interleaving these requests
with ordinary comparisons. It can stop different labels at different
depths, adaptively. Only branch answers and requested comparisons
are returned to the client.

Under any prior on strict orders, let T be the list of terminal
nodes, one per label. There is an exact simulator with expected cost

    O(n + H(T) + E C),

where C counts ordinary comparisons. One can condition throughout
on public information such as sorted anchors and the client's random
tape. Structural computation is free.

**Proof.** Maintain the posterior given the full simulator transcript.
This differs from the client's posterior. For a requested branch
already implied by comparisons, reply for free. Otherwise let v be
the current node of the requested label. Its terminal node X is a
strict descendant of v on every posterior outcome. Choose a deepest
node w below or equal to v with posterior probability at least 3/4
that X belongs to its subtree (including w). Each child has subtree
mass at most 3/4. Treat missing children as having zero mass.

* If both children have mass ≥1/16, compare to the boundary at w.
  On the two child events the answers are forced and opposite.
  The comparison carries at least 1/16 bit about T. Indeed one
  forced answer has marginal probability at most half, and mutual
  information averages the relative entropies of the conditional
  answer laws against the marginal.
* Otherwise test membership of the key in w's interval by at most
  two comparisons. Write S for success and E for the event that X
  is in neither child subtree. Then Pr(S)≥3/4 and Pr(E)≥3/16.
  If Pr(E and S)≥1/32, with at least this probability we have
  certified the entire requested path through the actual terminal
  node. Indeed on that event X is w or an ancestor of w. The two
  boundaries certify every step from v through w. No further paid
  tests on this label will be necessary, even if we cannot yet tell
  that this was its last test.
* In the remaining case Pr(S | E)≤1/6. Thus the membership test
  gives a constant amount of information about T, since E is
  determined by T. For example the relative entropy in bits between
  Bernoulli probabilities p≤1/6 and q≥3/4 is at least
  (1−p) log₂(1/(1−q))−1 ≥ 2/3.

Repeat until the branch is certified. The expected number of tests
in the completion case is at most 32n by summing the indicators of
actual last tests. For the other cases the chain rule bounds their
expected number by 16H(T). Ordinary comparison answers also consume
nonnegative information. These bounds apply to every truncation.
On null branches one may sort. Repeated comparisons can be cached.
The client cannot depend on private lookahead outcomes, so T is
well-defined before simulation. This proves the lemma.

## A single pass through all scales

Here is a different derivation of the [square-root bound](BATCH_VARIANCE.md).
It also quantifies the effect of improving the local theorem. Write
L=1+log₂ n. Suppose that for some fixed 1≤α≤2 the following holds
for a random prefix A of a matroid on m labels under any order prior.
Set θ=H(A)/m and g=E‖E[1_G | A]−E 1_G‖² for its optimum G.

* When θ>0 and g≤c m θ^α, given A we can predict u memberships
  at additional mean cost O(log₂(2/θ) E u), with E u≥c' mθ and
  expected wrong bits ≤δ E u/2. Here δ=1/64. We permit u=0.

The [epoch proof](RANDOM_EPOCH.md) gives this with α=2. Its linear
selection cost disappears when A is supplied. The only use of A
being a half was to find it and to ensure strict recursion on a
split. Here a prefix of any length satisfies the same rank identity,
and the interval tree ensures termination even on empty splits.

**Transfer theorem.** This hypothesis gives a Las Vegas algorithm
on arbitrary matroids with worst-input expected comparison count

    O(n (log₂(2L) + L^(1−1/α))).

In particular any fixed improvement of the exponent 2 yields an
improvement of the global exponent. At α=1 this route still costs
O(n log log n) from local sorting and the final intervals.

### Construct the client

For a fixed prior take a uniform sample of ⌈n/L⌉ anchors without
replacement and sort it in O(n) comparisons. Use the balanced search
tree of anchor boundaries with the anchors assigned consistently to
one side. Its height is O(L). Every leaf contains O(L²) labels
except on an event of probability O(n^−2). Indeed a fixed run of
⌈4L ln n⌉ positions misses the sample with probability at most n^−4.
Take a union bound over starting positions, independently of all
subsequent deletions. Handle bounded n directly.

At every internal node request the split A of all remaining labels
at that node. The node has an ordinary minor and its current prior
given the client history before this split. If θ≥1/L and the local
hypothesis applies, predict and fix the u selected labels, contracting
predicted winners and deleting predicted losers. Otherwise fix none.
Split the resulting minor into ordinary interval minors using the
already known split restricted to survivors. Process nodes in a fixed
parent-before-child order. Sort surviving leaves. Their total expected
cost is O(n log₂(2L)), including the exceptional event. Ignore private
lookahead throughout.

At a node with e wrong fixings relative to its own exact answer,
at most e residual bits change by [one-fixing](SCORE_WINDOWS.md#a-sharper-consequence-for-arbitrary-matroids).
Splitting after fixing is exact for the changed answer. By triangle
inequality the final expected errors are at most twice the expected
sum of e, hence at most δn since fixed sets are disjoint.

### Two budgets over the client transcript

Maintain the sum of marginal variances of all current true winner
bits in the pending minors. Every split saves at least its g in
expectation, by total variance, even when other nodes are correlated.
Learning local comparisons only saves more. Removing fixed labels
cannot increase this sum. Switching to the changed answers adds
at most E e by the 1-Lipschitz variance function. Thus

    ∑ E g ≤ n/4 + δn/2,       ∑ E m ≤ O(n L).

The entropy of the client's transcript bounds H(T) given anchors
and coins. Split answers cost their conditional entropies mθ.
Ordinary comparisons each cost at most one bit by the chain rule,
including when their number is adaptive. The prediction comparisons
sum to O(n log₂(2L)) in expectation by disjointness. We can expose
fresh independent coins just before each use, so conditioning on
the whole tape in the path lemma does not increase the entropy bill.

* Splits below the density threshold cost O(n) bits by the size sum.
* Where prediction applies, the sum of expected mθ is O(n) by
  the lower bound on E u.
* Otherwise mθ ≤ c^(−1/α) m^(1−1/α) g^(1/α). Summing over nodes
  and histories by Hölder costs O(n L^(1−1/α)), with direct summation
  for α=1.

Apply the path lemma. This gives the claimed distributional cost
and δn mean errors. The [same minimax and shared-sample repair](BATCH_VARIANCE.md#5-convert-to-an-exact-worst-input-algorithm)
give exact worst-input expected cost with the displayed monotone
factor. This is a comparison result. In particular it assumes no
efficient implementation of the posterior searches.

## Where a tight example must spend entropy

Here is an unconditional consequence for α=2. Fix δ and the constants
of the algorithm above. Suppose along some sequence of priors every
predictor with at most δn mean wrong bits needs Ω(n√L) expected
comparisons. Then for some constants a,A,K>0 the unpredicted nodes
with

    a/√L ≤ θ ≤ A/√L,       c θ² < g/m ≤ K θ²

have expected total size Ω(nL). Empty nodes are ignored. Thus a
uniform label must encounter this regime for Ω(L) levels in expectation.
This is a necessary condition for hardness at this scale. It gives
no lower bound on the cost of such priors.

Indeed the remaining high-variance nodes must contribute at least
β n√L split entropy for some β>0, since the other costs are lower
order. Those with θ<a/√L cost O(a n√L) by the total size bound.
Those with θ>A/√L cost O(n√L/(cA)) by mθ≤g/(cθ).
Those with g>K mθ² cost O(n√(L/K)) by Cauchy–Schwarz.
Choose a small and A,K large. The surviving entropy divided by
A/√L gives the assertion. Since any one depth costs at most n in
size, a single exceptional scale cannot explain tightness.

[Joint information](JOINT_SPLITS.md) gives a further restriction
on these nodes by accounting for the entropy of entire answers.

## Verification scope

[Lean](../../LinearMatroid/StoppedPaths.lean) proves the terminal-prefix
certificate for binary paths, the probability case split and the
summed test budget from information and completion charges. The
information inequalities, simulation and transfer theorem are written
proofs. This argument uses the [growing-block proof](GROWING_BALLS.md)
only through the local hypothesis at α=2.
