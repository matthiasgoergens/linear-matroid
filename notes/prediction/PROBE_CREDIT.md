# What can a verification test learn per comparison?

Suppose a comparison experiment produces a transcript T. A verifier
can then inspect membership bits of the correct basis G, choosing each
label using T and earlier replies. How unlikely can the resulting
path look under an independent guess?

[Noisy probes](NOISY_PROBES.md) bounds a difference of probabilities
using the maximum depth. Here we bound **log loss**, additive across
all the tests of a given mask. Even when the choice of tests depends
on the comparisons, we pay only for the bits actually read. The price
of this formulation is a different reference distribution. It can
give positive probability to masks that are not bases.

## A test for the general conjecture

Let R be the largest optimal worst-input expected comparison cost
per label through size N ≥ 2. Fix any K ≥ 1, possibly depending on N.
There is a matroid of size n ≤ N, a prior on strict orders and a
random mask Z coupled to its minimum basis G. Put

    λ = 1/(1+2^K),    α = log₂(1+2^(−K)),    b = O(K/R).

All the following hold on this same prior.

* Every membership probability is between 0.0867 and 0.9133.
  The single-child [local record](LOCAL_RECORD.md) bounds still hold
  with the constants below.
* Even given Z=z, the chance of a mistake at **every** label in a
  specified nonempty S is at most 2^(−K|S|). The set can depend on z.
* Run any comparison experiment of expected cost c. Then let a test
  see T **and Z** and make an adaptive sequence of distinct queries to
  G with answer string A of expected length m. In the reference
  experiment keep the law of T, draw Z independently from its marginal,
  and answer the queries using Z with independent flips at rate λ.
  Write Q for this reference law. Then, in bits,

      D(law(T,Z,A) || Q) ≤ b c + α m.                          (1)

Private seeds may be included in T. A test can stop at any time.
It may evaluate many proposed exchanges, caching membership probes
between tests. The comparisons must all precede access to the mask.
The mask is an analytical device. An optimiser does not get to see it.

In particular a test of T and G alone that always accepts satisfies

    E_T log₂(1 / Pr[independent mask passes T]) ≤ b c + α m.  (2)

Here the independent mask has the fixed law of Z plus the flips.
The depth in (2) is measured on **real** inputs only. The test must
be defined on the whole cube, including invalid answers. Apply data
processing conditionally on T to the acceptance bit. A test that
rejects every invalid mask can use a lot of probes even on valid
answers.

For example, if failure of linearity gave R tending to infinity,
take K = ceil(√R). No experiment with c expected comparisons and
m ≤ c·2^(K/2) can then check Ω(c) bits of log loss in (2).
More generally, fix a constant K. To prove linearity it suffices
to find a test with c positive whose left side in (2) exceeds
αm + εc for an absolute ε > 0, uniformly on the proposed records. This only needs to work against
the above candidate priors and reference laws. No such universal
test is known here.

There is also a [version using only genuine bases](#a-test-using-only-genuine-bases).
It allows arbitrary computations on the independent candidate, at the
cost of measuring distance to consistency instead of exact survival.

## Put a price on describing an approximate optimum

For a mask X define the rate-distortion Lagrangian in bits

    F(X) = min_Z [ I(X;Z) + K E dist(X,Z) ],

with Hamming distance and arbitrary channels from X to same-length
masks. It lies between zero and the number of bits, by sending X.
All spaces are finite. Continuity follows by minimising a continuous
function over a fixed compact set of channels. Dropping coordinates
can only decrease F by data processing. Under any coupling of X,Y,

    F(Y) ≤ F(X) + K E dist(X,Y).

Indeed draw Z from the optimal channel at X, so I(Y;Z) ≤ I(X;Z),
and use the triangle inequality. Permutations and fixed bit flips
preserve F.

As in [local record](LOCAL_RECORD.md#put-a-price-directly-on-errors-and-comparisons),
write V for minimum expected membership errors plus a times expected
comparisons, W for the sum of membership variances. Take

    d = 0.1735,       μ = 0.00025,       ν = μ/K.

Choose a so the maximum over instances and priors through N of

    (V − μW − νF(G))/n

is d. It starts at zero and exceeds d at price one on a fair pair.
The same calibration gives a = Θ(1/R) uniformly in K. Indeed d ≤ aR
and V/n ≤ d + 5μ/4 < 0.174 everywhere, enabling the same minimax
and [ticket repair](../repair/TICKET_REPLAY.md) argument. Set b = a/ν.
Take a maximiser and a minimising channel from G to Z, run with
coins independent of the order and experiments conditional on G.

For an experiment costing c without probes, write F_T for F on
the posterior mask law. Reusing the entire instance at each leaf
and cancelling the size and variance terms gives

    ν (F(G) − E F_T) ≤ ac.                                    (3)

For the single-child compression of LOCAL_RECORD, conditioning
cannot increase F on average (reuse the channel). Dropping the
reported coordinates and changing s kept bits costs at most K E s
extra. Consequently with k reported and e wrong, the local bound is

    d E k + μ(B+U) ≤ ac + E[e + (1+2μ)s],

where B is summed mean squared marginal movement and U is summed
posterior variance on removed labels. Forcing one majority decision
has s ≤ e and yields the stated marginal bounds. The same proof
does not split F among multiple children.

## Why the reference experiment works

Given T, make a new description by retaining Z and **patching**
the visited positions to their actual values. Call the number of
changed bits J. The patched mask is determined by T,Z,A. Its
distance from G is precisely dist(G,Z) − J. Hence

    E F_T ≤ I(G;Z | T) + H(A | T,Z) + K E[dist(G,Z) − J].

The path can depend on earlier actual answers. Every query fixes a
fresh coordinate, and the decoder can retrace it. The channel has
I(G;Z | T) = I(G;Z) − I(T;Z) by conditional independence. Subtract
from the original description cost and apply (3) to obtain

    I(T;Z) + K E J − H(A | T,Z) ≤ b c.                         (4)

In the reference experiment the negative log probability of the
actual path given T,Z is exactly α|A| + KJ. No stopping date is
sent, since answering those bits reaches the same leaf. The chain
rule for relative entropy now gives (1). In particular a test fixed
before T and ignoring Z satisfies I(T;A) ≤ bc + αm, by splitting
off the nonnegative divergence of the marginal answer law from
the reference answer law.

Using instead the cross entropy at flip odds 2^(−K/2) in (4) gives

    I(T;Z) + (K/2) E J ≤ b c + log₂(1+2^(−K/2)) m.             (5)

Thus even a search explicitly looking for mistakes in Z pays for
them at rate O(1/R) per comparison plus exponentially little per
membership read. This holds for an entire adaptive search, with
the same Z used throughout.

## How errors can cluster before comparisons

Fix z of positive mass and nonempty S. Patch z by flipping S just
when all its positions are wrong, and only on Z=z. If the conditional
chance is p, the extra information needed is at most Pr[Z=z] h₂(p).
This alone gives K|S|p ≤ h₂(p). For the sharper claim, perform the
patch on that event with independent probability t. The information
cost given z is now h₂(tp) − p h₂(t), since given G,z the extra
flag uses a fresh coin exactly on the event. By optimality,

    K|S|tp ≤ h₂(tp) − p h₂(t).

Divide by tp for p>0 and take t down to zero. The right hand side
tends to log₂(1/p), proving the claim. In particular the expected
number of errors conditional on any z is at most n·2^(−K).
No independence of errors is asserted.

## A test using only genuine bases

After T choose **any** subset S(T), of expected size m. For a basis H
write d_T(H) for the least number of changes on S(T) needed to agree
there with some optimum still possible after T. Optimise freely over
the other labels. We may even require a supported completion. With
H independently drawn from the actual optimum distribution,

    E_T [−log₂ E_H 2^(−K d_T(H)/2)]
        ≤ b c + [log₂(1+2^(−K/2)) + (K/2) 2^(−K)] m.           (6)

This includes sets chosen by inspecting all the comparison outcomes.
For example take the endpoints of the comparisons, so m ≤ 2c even
with adaptive stopping. If R diverges and K = ceil(√R), the expected
log loss in (6) is o(c). The bound allows the elimination of almost
every independent basis exactly. A linear budget cannot typically leave
only exponentially little prior mass even after allowing a small
fraction of endpoint changes.

To prove this, for the analysis draw H' from the conditional law of
G given Z, independently of everything else given Z. It has the exact
basis marginal. Also I(T;H') ≤ I(T;Z). Since G itself is feasible,

    E d_T(H') ≤ E dist_S(G,Z) + E dist_S(Z,H')
              ≤ E dist_S(G,Z) + m 2^(−K).

The second inequality uses conditional independence and the singleton
error estimate, even though S can depend on T. Apply (5) reading
exactly S. For each t the negative log in (6) is at most

    D(law(H' | T=t) || law(H)) + (K/2) E[d_t(H') | T=t],

by nonnegativity of divergence to the normalised exponentially
weighted basis law. Average and substitute. This uses no probes at
the verifier. In particular it avoids testing arbitrary rank
predicates on masks outside the set of bases.

For a concrete interpretation let L_t be the negative log on the
left. For every t, **at least** 2^(−L_t−1) of the true basis law
is within 2(L_t+1)/K edits on the chosen labels. Indeed the
contribution to the exponential average from farther bases is
at most half its value. Thus if c grows, m ≤ 2c and R diverges,
with probability tending to one at least 2^(−o(c)) of the law
is within o(c) endpoint edits, by Markov. This is a necessary
condition on an extremal prior. It does not follow for every
prior that happens to be difficult for one particular algorithm.

## Quantitative consequence for the comparison problem

Take R ≥ 2 and K = 2 ceil(log₂ R). The same coupling before the
variational step gives, **for all experiments on one prior**,

    I(T;H') + ceil(log₂ R) E dist_S(G,H')
        ≤ O((c log₂ R + m)/R).

Here H' is a genuine basis with precisely the same marginal law as G.
Its coupling to G is fixed before the experiment. In particular if
m ≤ 2c we can charge O(1/R) expected disagreements per comparison,
even on labels selected after seeing the comparisons. With probability
at least 1/2 over transcripts the independent basis mass within

    O(c/R + 1/log₂ R) edits on S

of a supported completion is at least 2^(−1−O(c log₂ R/R)), by
Markov and the edit ball estimate. Taking S to be the entire ground
set works too when c ≥ n/2. Thus one route to a linear upper bound
would be to show that every candidate hard prior admits a comparison
experiment of mean cost n that, with probability greater than 1/2,
leaves at most 2^(−εn) prior mass within εn edits of the surviving
family for some absolute ε > 0. This particular route needs a separate
argument for concentrated priors. A prior supported on 2^o(n) answers
can already fail this test even if it is easy to solve.

## How this limits exchange tests

Suppose after T a verifier checks a list of proposed directed
exchanges, rejecting a mask if any exchange it permits contradicts
the transcript. A true basis always passes. To apply (2), one must
specify how to evaluate the tests on arbitrary masks, for example
by evaluating the same rank predicates there. If each successive
check rules out at least half the remaining reference mass, the
expected number of such checks is at most bc + αm, by multiplying
conditional survival probabilities. The probes needed to establish
the rank predicates count towards m. Counting just the two endpoints
of an exchange would generally be invalid.

Unlike the [raw entropy record](OUTSIDE_ANSWER.md), the bound applies
on a prior with every bit uncertain. Unlike the earlier signed
simulation, it can measure exponentially small survival probabilities.
Neither estimate supplies a general way to choose useful comparisons.

[Lean](../../LinearMatroid/ProbeCredit.lean) checks distinctness and
replay of adaptive paths, the exact Hamming saving and the algebra
of (1), (5), (6) and the edit ball bound given their scalar premises. The channel optimisation,
entropy inequalities, limiting calculation and matroid reduction are
written proofs.
