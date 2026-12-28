# Comparing many potential exchanges together

There are two ways to share tests. A hypothetical answer can nominate
its own comparisons for testing **other** hypotheses. A single batch
can also earn credit for many exchange directions, provided they do
not keep telling us the same thing. The first gives a worst-input
elimination algorithm. The second gives a bound in bits for a whole
batch, even when the relevant exchanges are hidden from the tester.

Use minimum bases in strict order. A basis A requires x before y if
x belongs to A, y does not, and A−x+y is a basis. The algorithm can
compute all these requirements on hypothetical answers for free.

## Give each candidate its own graph

Let π be any distribution on candidate bases. Give each A a graph
D(A) of comparisons. For independent A,B from π draw

* A's required arrows on pairs in D(B),
* B's required arrows on pairs in D(A).

Let β be the probability that the combined digraph contains a directed
cycle. The graphs can even be disjoint. A two-cycle is a symmetric
exchange nominated by both sides. Longer cycles need no such pair.
If D(A) is a clique on S(A), a cycle uses only the intersection of
the two private sets, whose identities need not agree.

**Algorithm.** Draw A alone, learn the directions on D(A) in the
actual order W, and discard every candidate with a contrary requirement.
For **each fixed W**, expected discarded π-mass is at least β/2.

Indeed a cycle has an arc pointing backwards in W. So either A's
test refutes B or B's test refutes A. Their probabilities are equal.
The comparison cost is that of one graph. A clique on m labels costs
O(m log(2m)) by sorting. Even a random graph selected privately with
A works by including its random seed in the draw.

[Lean](../../LinearMatroid/CrossTests.lean) proves the cycle argument
and the averaging inequality for all finite multisets of candidates.
Repeated entries implement rational weights. Any constraints certified
by the test may be used, including indirect comparisons. For adaptive
tests use the graphs actually certified on W and take β for that W.

### From elimination to optimisation

At each history use the endpoint distribution of uniform ordered
[distant pairs](FAR_HALVING.md) of surviving candidates, with Hamming
distance greater than n/48. A discarded endpoint fraction z kills at
least fraction z of those pairs. With F the pair count, the potential
log₂(1+F) drops by at least z/2 when F > 0, since F/(1+F) ≥ 1/2.
It starts at most 2n+1. Thus if every nonterminal history admits tests
of positive β with expected cost at most Kβ on every consistent input,
prediction costs O(Kn) expected comparisons. Use a minimising finite
choice at each of the finitely many histories, dropping redundant
queries. Equivalently retry a failed round at the same history if
discarding its incidental information. Positive expected elimination
ensures almost sure progress. At zero pairs any survivor misses at
most n/96 winners. [Repair](../repair/PREDICT.md) gives the linear
Las Vegas conclusion for a uniform constant K across all matroids.

This does not work on every arbitrary menu. In the
[affine menu](FAR_HALVING.md#limitation-even-on-widely-separated-menus)
on n = 2^m labels, each directed requirement under the uniform law
has probability at most p = 3^m/(n(n−1)). A cycle must include an
A requirement tested by B, since B requirements alone are acyclic.
By independence β ≤ 2p E|D(B)| for that law. The distant-pair
endpoint law has the same bound up to an absolute factor by the
constant probability of distance in that example. One cannot assume
such a menu arises as the full set of survivors.

### A restriction on the hard distributions

Take the [raw entropy record](OUTSIDE_ANSWER.md) with price b = Θ(1/R).
Use π equal to its optimum law. Test A's graph on a fresh order W
from the record prior, independently of A. Include A in transcript T.
If z is discarded mass, the posterior is supported on prior mass
at most 1−z. Hence

    β/2 ≤ E z ≤ E[−log₂(1−z)] ≤ I(G;T) ≤ b E comparisons.

In particular, privately nominating O(1) exchange partners at a fixed
uncertain label cannot find a common symmetric partner with constant
probability if R diverges. Even knowing **one's own complete basis**
on each side requires Ω(R) expected nominations per side for the
same rule on the two sides. Compare the stronger Ω(R log R) for
a single public list. This private bound requires mutual nomination.

## How to count more than one bit per batch

An elimination fraction is at most one. To analyse larger batches
use a second tree that reads the **candidate**, without querying
the actual weights. At a transcript t let D be any graph whose
directions the transcript certifies. The tree may depend on t.
Start with the original candidate law π, **before** observing t.
At a node pick a pair in D and split the current candidates into
three classes according to their requirements on it.

    +    require forward       mass p
    −    require backward      mass q
    *    neither               mass 1−p−q

Masses are relative to that node. Continue separately in each class.
Each candidate accumulates a score along its path. Give a + response
log₂((p+q)/p) bits, a − response log₂((p+q)/q), and a star zero.
Ignore empty branches. Arbitrary extra partitions at zero score are
also allowed. Call the final score s_t(A).

**Pointwise bound.** For every orientation at t,

    Σ_{A compatible with t} π(A) 2^s_t(A) ≤ 1.                 (1)

At a fork at most one constrained child can survive. Its multiplier
gives it at most the combined mass of the two constrained children.
The free child retains its mass. Induct from the leaves. An unscored
partition simply adds the child bounds. [Lean](../../LinearMatroid/ExchangeScore.lean)
verifies the weighted recursion for rational masses, including
zero-mass branches, for a fixed orientation and ternary tree.

Thus the total surviving prior mass with at least k bits is at most
2^(−k). In particular if all but ε of the prior attains k bits then
the entire surviving mass is at most ε+2^(−k). This is a deterministic
statement for that outcome.

**Information bound.** Let π be the actual answer law and G the
answer. Even with the choice of tree made after the experiment,

    E s_T(G) ≤ I(G;T).                                         (2)

For each outcome normalise the weights on the left of (1) to a law.
Relative entropy of the posterior against this law is nonnegative.
Expanding it gives the conditional mean score at most the posterior
divergence from π, since the normalising constant is at most one.
Average over outcomes. On the same hard prior as above the right
side is at most b times the cost of obtaining the transcript.

For a fixed requested graph and a reveal tree fixed before the
answers, the mean score is especially simple. Each reached node
contributes in expectation

    (p+q) h₂(p/(p+q)) ≥ 2 min(p,q) ≥ 2pq,                      (3)

with zero contribution at p+q = 0. The first inequality uses
concavity on each half of the binary entropy curve. The last term
is the chance of a symmetric exchange for **two fresh candidates
conditioned on the path to this node**. Sum with node reach
probabilities. Thus there is a direct way to amortise comparisons
across several conditional contests. A privately selected graph is
also fine if the selecting candidate is an independent draw. Fix
that draw first and score the fresh law.

For example take a direct sum of k parallel pairs and ask all k
pair comparisons. With independent fair choices of winners the
score is k. If instead one fair bit chooses the same side in every
pair, the first fork earns one bit and every later one earns zero.
Unconditional independent draws would exhibit k/2 symmetric swaps
in expectation in **both** examples. A linear lower bound on those
swaps alone cannot justify a linear information gain.

## An algorithmic target

It suffices, on each proposed record, to learn a graph with positive
expected comparison cost c and get Ω(c) expected score. For a
preselected graph one may charge O(n + H(directions)) by
[graph entropy](../entropy/STAR_ENTROPY.md), or just compare the
requested pairs when that is cheaper. Only the proof needs to know
the realised trits. We have no general construction with this rate.
In particular the hard case can have very few initially frequent
exchanges, and exposing one trit can determine many others.
