# A hard exchange graph must spread its edges across cheap rectangles

[Local ranks and unequal costs](../certificates/LOCAL_LOAD.md) remove the log n
minimum length in section 5, allow total Kraft mass O(n), and replace
the rounding proof by deterministic single-ticket insertions and
deletions.

Fix an integer d ≥ 1 and constants η > 0 and 0 < δ < 1. On the
[record priors](../entropy/DECISION_PRICE.md), if expected linear comparisons
fail, the following must hold with probability tending to one.
One may first do any O(n) expected comparisons. Work at the true
minimum basis G, with cheaper winners pointing to dearer losers.
Allow a menu of exp(O(n)) dictionaries, fixed given the preliminary
transcript. Each dictionary contains polynomially many rectangles
A × B of labels. It is truthful if every label in A is cheaper than
every label in B in each rectangle. Rectangles need not consist
of exchanges.

**For every truthful dictionary**, one can retain at most dn
unverified exchanges such that

* at least (1−δ)n labels have retained degree at least d,
* each rectangle contains at most η log₂(2n) retained edges.

The retained set can depend on the dictionary. Include all exchange stars
to bound the maximum degree too. Include a rectangle per internal
node of a network of true directions, taking all inputs reaching
it times all outputs reachable from it. Then **even counting a pair
at every node on every possible route**, each node has this load
bound. One may include many networks in the same dictionary.

For example, take the [replacement order](PRICE_ROUTES.md), available
in O(n) bits. For each retained s → t charge **every** node of the
order interval [f(s),q(t)]. Their total incidence is at most
η n log₂(2n). One can also charge a whole chain once per
incident edge, at a cost depending on the chain length (section 4).

The universal result here is a comparison preparation. A failure
of the combinatorial conclusion on every input of a minor-closed
class gives **exact expected linear optimisation** on that class
(section 3). We do not know how to force such failure in general.

## 1. Buy a rectangle with a single price

Set L = log₂(2n). Fix k = ⌈c n/L⌉ for any constant c ≥ 1. In
deterministic O(n) comparisons prepare for **every** choice of kB
rectangles from a single dictionary, where B is any fixed positive
integer. Repeats are allowed. Include empty padding. The constants
may depend on c, B, menu size exponent, dictionary size exponent
and the requested error ε.

For each selected rectangle give its index and a gap price separating
its two shores in the true order. This costs O(L) bits per rectangle.
Give the basis and dictionary index too. Each winner uses the minimum
price among selected rectangles containing it on the left, default n.
Each loser uses the maximum among those containing it on the right,
default zero. On every covered exchange the two prices are in the
correct order and separate the keys. Hence the [price chain](PRICE_CHAIN.md#3-probe-the-final-chain-once)
certifies all covered exchanges outside εn exceptional vertices in
O(n) comparisons. This is simultaneous over all choices, though
the exceptions can depend on the choice. Only comparisons cost
anything.

**Fractional version.** After this preparation choose any distribution
on the rectangles. Call an exchange heavy if its probability of being
covered exceeds 1/(kB). Among still unverified heavy exchanges take
a maximum matching. With kB independent draws each matched edge is
hit with probability at least 1/2. Yet any outcome can hit at most
εn matching edges, by the preceding guarantee. Thus the matching has
size at most 2εn. Its endpoints give a set Z of at most 4εn vertices
meeting every unverified heavy edge. No sampling by the algorithm
is required. The distribution may depend on the entire run.

## 2. A sparse selection, with no assumption on overlap

Take any subgraph H of the still unverified exchanges. Start with an
empty selection F. Give each rectangle R weight

    w(R) = (1+B) ^ |F ∩ R|.

Let W be their sum, including an always empty rectangle of weight 1.
Add any unselected edge of H having an endpoint of F-degree below d
and satisfying

    k B Σ_{R containing the edge} w(R) ≤ W.

Repeat to exhaustion. Each step raises the sum of degrees clipped
at d by at least one, so |F| ≤ dn. Each step increases W by at most
W/k, even if the chosen edge belongs to every rectangle. Thus with
at most (2n)^a rectangles including the padding,

    (1+B) ^ |F ∩ R| ≤ W ≤ (2n)^a exp(dn/k).

Take c = max(1,d) and log₂(1+B) ≥ (a+2)/η. This gives the claimed
load simultaneously. Using large fixed B has a comparison cost in
section 1, independent of n.

Apply the fractional version with the **final** normalised weights.
At any vertex with F-degree below d every unselected incident edge
of H is heavy. Consequently for every such vertex outside Z, all
its incident edges in H−Z belong to F. In particular its degree in
H−Z is below d. This deterministic statement works for arbitrary
matroids, every truthful entry and every H, even chosen in hindsight.

[RouteLoad.lean](../../LinearMatroid/RouteLoad.lean) verifies the exact
multiplicative update, the integer power bound for every run, and
existence of a terminal selection of size at most dn satisfying the
simultaneous blocking test. It also checks the weighted averaging
step that finds a rectangle hitting more than a 1/(kB) fraction of
any nonempty list of heavy edges (apply `many` with parameter kB).
It permits arbitrary incidence systems.
The logarithmic estimate, pricing and optimisation are written proofs.

## 3. From too few choices to exact optimisation

For the record-prior assertion take H to be all unverified exchanges
after section 1. By [decision pricing, (3)](../entropy/DECISION_PRICE.md#uniformly-over-all-candidate-bases),
the expected maximum number of low-degree vertices after deleting
4εn labels is at most 280·36^d εn + o(n), allowing either rounding
down of the deletion count or an extra constant in the bound.
Add back 4εn. If any truthful entry fails the assertion even on
the original, larger graph, the maximum plus this allowance exceeds
δn. Apply Markov and then let ε decrease to zero. For each fixed ε
the extra experiment has linear cost, and the failure event on the
original graph is independent of ε. No union bound over entries
is involved.

Here is the algorithmic version without hard priors. Suppose on
each ordinary minor and each order there exists a truthful entry
for which the selection is impossible, with fixed d, η, δ and
uniform menu bounds. One can allow a preliminary linear comparison
experiment and require failure with fixed positive probability.
Apply sections 1 and 2. At G, after suspending Z, more than
δn−4εn labels have degree below d outside Z in the uncertified
graph. Search all bases and all sets of size at most 4εn, counting
an exchange unless the transcript proves the basis member cheaper.
Choose the largest such count of low-degree labels. Orient so at
least half are rows, using the reversed dual when necessary. Only
suspend the outsiders in the chosen set.

Run [nominations](../certificates/NOMINATION.md) for rounds 0 through d. Every
counted row has at most d cheaper unsuspended choices. If h₀
outsiders were suspended initially and z is the maximum nonnegative
score w−3h, then h grows by at most w ≤ z+3h per round, so the
last round has w ≤ 4^d(z+3h₀). Every counted row nominates itself
by then. Thus z ≥ (δ−4ε)n/(2·4^d) − 12εn on success. Take ε small
enough for a positive linear score. The half-sample repair of
NOMINATION saves at least z/2 labels in expected recursive volume.
Use the original polarity for recursive calls, converting any dual
minor solve by complementation and reversal. Retry independent
preparations if necessary until the observable score passes the
threshold. This proves the exact comparison claim.

## 4. Charge a whole chain when its price order is known

For a collection of chains in the replacement order, a pair can
use a chain if [f(s),q(t)] meets it. All such pairs are served by
one **ordered list of prices**, one per chain node, as in
[price routes](PRICE_ROUTES.md#charging-a-choice-of-chain).
Give s the price just before the first reachable node, and t
the price just before the last node reaching q(t), using their
replacement labels' actual ranks. On a served pair those nodes
exist and the inequalities hold. Combine different chains with
the same min/max rule as section 1. A chain of length h takes
O(L + log₂ binom(n,h)) bits including its name in a polynomial
dictionary, by sending its increasing rank set.

Thus the ordinary load bound applies to the entire chain for
bounded h. For unrestricted h one should weight the capacity by
its description cost. We give the extension next.

## 5. Arbitrary description costs

A service R is a set of exchanges supplied with prices as in section
1. Its public codeword names both the set and a valid pair of price
bounds per served endpoint, one per shore. The choice of codeword
can depend on the order. Within an entry require finite prefix codes
of positive lengths c(R), and include all price information in the
length. As before the service sets can overlap without restriction.

The following extension is a written proof. The same conclusion holds with load **η c(R)**, assuming c(R) ≥ L
(round up and pad). This permits exponentially many services and
different encodings at different scales, simultaneously. For chains
one can charge O(L + h log₂(en/h)) even if they overlap. Here is an
alternative proof of the selection step.

Fix a large constant A. Prepare for concatenations costing at most
2An bits, using the price chain as before. For any distribution μ
on the services, call an exchange heavy at

    Σ_{R containing it} μ(R)/c(R) > 1/(An).

In any nonempty matching of still unverified heavy edges, some
service hits a fraction greater than c(R)/(An), by averaging. Pick
it and repeat on the remainder until at least half the original
matching has been hit. Each choice costs less than An times the
fraction of the then remaining matching it hits. Before stopping
there are more than half the original edges left, so the total
cost is at most 2An. The same 4εn deletion bound follows.

In particular, if the number of labels of degree below d in H−Z,
including deleted labels, is at most δn for **every** such deletion,
then for each μ we can serve at least (1−δ)n labels. Each served
label chooses d distinct incident light edges. Count selections
with multiplicity for now. The μ-average of the number chosen in
R divided by c(R) is at most d/A. By finite minimax we get a
distribution on such assignments with expected count in each R
at most d c(R)/A.

Draw each label's assignment independently from its marginal.
For a fixed R its count X is a sum of independent variables in
[0,d]. For any b > 0, convexity on this interval gives

    E 2^(b X/d) ≤ exp((2^b−1) E X/d).

Choose b = 4d/η and A ≥ 2(2^b−1). The chance X > η c(R)
is at most 2^(−3c(R)). By Kraft the sum is at most 2^(−2L).
To preserve the number served **exactly**, use the following
rounding instead of independent draws of the blank indicators.
First trim each assignment to exactly ⌈(1−δ)n⌉ served labels,
so the marginal service probabilities sum to this integer.
While two probabilities are fractional, move them in opposite
directions to one of the two endpoints of the feasible segment,
choosing the probabilities of the two moves to preserve the mean.
Then draw edge sets independently conditional on each label's
resulting service bit, using its original conditional marginal.

Indeed the exponential moment under independent draws is a product
of factors 1+pᵢ aᵢ where aᵢ ≥ 0 is the conditional moment minus
one for that label (use zero at zero probability). On each rounding
segment this product is concave since the two slopes have opposite
signs. Its expectation therefore never increases, for every R.
The same union bound proves existence. Forget duplicate edges.
Each served label still has its own d distinct neighbours.

This gives the same exact optimisation criterion. If no selection
exists, there is a deletion of at most 4εn vertices leaving too many
low-degree labels for the nomination test to fail. In particular
the obstruction is simultaneous for services with different prices
per endpoint, even when no single rectangular cut describes them.
