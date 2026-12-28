# Probe both keys and choose the graph afterwards

[Directional freezing](MOVING_CUT.md) avoids the graph description charge for growing public orders by counting incoming changes.

There is a simpler solver for [hidden cuts](ADAPTIVE_CUT.md).
Whenever the scan gets stuck, **probe both named keys**, skipping
points. There is no attempt to infer which key needs work, whether
it is safe, or where a pending boundary lies.

This change lets a proof choose its dependencies after seeing the
entire execution. It also lets the public partial order change
between scans. In particular, comparisons can reveal groups as
the requests arrive. We charge for describing the obstructions
that remain. Finding a cheap description in general is open.

## The algorithm

Fix a prior on strict orders Π of n labels, a deterministic client
asking adaptive submodular greedy requests as before, and h ≥ 1.
Take m = ceil(8h) + 1. At any time a deterministic auxiliary
routine may spend additional comparisons and supply any certified
partial order P to the next [poset scan](POSET_CUT.md). It sees
the search history. It may forget comparisons. Assume finite
executions of the routine and client. Let L be the expected total
number of auxiliary comparisons.

Keep a single chain and a raw open interval per nonpoint across
all requests. Each scan uses its current P for propagation only.
If the scan answers, return the answer. Otherwise run one search
on each nonpoint of the pair in a fixed order, updating the
posterior in between. Finish the round even if the first search
would suffice. Then scan again.

A search groups gaps in the raw interval by their posterior
probabilities. Give each gap of mass above 2^(−m) its own heavy
group, and greedily pack the remaining runs up to that mass.
Find the group by binary search in O(m) comparisons. A heavy
reply inserts the key at its known point slot. A light reply
replaces its interval by the open span of the group. As before
all gaps are covered, and the interval strictly shrinks unless
the key is promoted. Use sorting on null histories. Only weight
comparisons count. All decisions use public history and the
prior, and the solver is correct on every order.

## A certificate of the execution

After a run choose any graph R pointing forward in truth.
For each failed scan let x be the stopped key, y the key of
the strict drop, and l,u the propagated slots. Require at
least one of the following.

1. An arc i → y of R has tᵢ ≥ lᵧ, where t is true position.
2. An arc y → i of R has tᵢ ≤ uᵧ.
3. R contains y → x. The scan already guarantees lₓ < uᵧ.

A valid choice is the union over failed scans of
`(D ∪ D P) ∖ P` using the current request's true need relation D
and that scan's P. This follows from the
[obstruction lemma](../../LinearMatroid/PosetCut.lean). One may
keep just one witnessing arc per scan, or add any true arcs
to simplify the description. There is no requirement to reproduce
the answer from R or to keep arcs from successful scans.

Freeze intervals on first safety for this single hindsight R
exactly as in [the original proof](ADAPTIVE_CUT.md#a-changing-chain-and-frozen-intervals).
A key is safe when its raw interval contains no true R-neighbour,
or when it is a point. At safety assign the largest frozen upper
boundary of earlier safe predecessors as lower target and the
smallest frozen lower boundary of earlier safe successors as
upper target. Omit missing targets. Each target is strictly on
its designated side of the key. Readiness means safety with both
obligations satisfied. Only a key's own search can change its
readiness, since targets are assigned once and never revised.

In cases 1 and 2 the raw interval of y contains a neighbour.
In case 3 both keys cannot be ready since their raw intervals
would already force y before x. Choose one unready key per round,
independently of the colouring below given Π and R. The other
probe cannot make the chosen one ready before its turn.

Charge the chosen search as follows.

* If it makes the key safe, charge the key once.
* If it starts safe and clears a pending side, charge that side
  once. These first two rules use at most 3n charges together.
* If it stays unsafe, its new interval contains the latest
  predecessor or earliest successor in R. Select such a pointer.
* Otherwise a pending target lies strictly inside the new interval.
  For example, a lower target exceeds the new lower boundary and
  is strictly below the key. Select such a target.

The last two cases are light replies. **A target still owed after
the search predicts the reply just as a neighbour does.** This
replaces all median probes and the inference about hidden events.

## Bound with a cut chosen in hindsight

Draw any hidden colouring C with sides A,B after seeing Π and R.
Write J = I(Π_A ; Π_B | C). Let F be the expected number of rounds,
V the expected number of individual searches and Z the expected
number of last-case charges plus pointer charges crossing C.
It suffices that

    F ≤ 3n + h Z.                                                (1)

For example, each selected pointer may cross with probability
at least 1/h. Only the total weighted coverage matters. A key
searched repeatedly contributes repeatedly. No separation at
all is required for pending targets.

**Theorem.** Under (1) the expected comparison cost is

    O(h (n + L + H(R) + J)).

One can replace H(R) by the entropy of any description determining
the graph. In particular a fixed public P and a deterministic
client recover the earlier bound using H(T) for the conversation.
The policy has no dependence on this description. The certificate,
including the choice of colouring, may be optimised for that policy.

**Proof.** As in [the tape argument](ADAPTIVE_CUT.md#paying-for-a-light-reply),
start two private records containing C and their own suborders.
Share both monotone insertion tapes of total length O(n), R and
the two pointer tables. Given R, target multiplicities encode
the pointer tables in at most 4n bits by uniqueness of extrema.
Also share the number of searches of each key at first safety,
or a never flag. Unary codes and flags cost at most O(n) plus
the realised number of searches. Given a public prefix, this
recovers every frozen interval so far and every assigned target.
The initial mutual information is therefore at most

    J + H(R) + O(n) + V.

A public auxiliary comparison can increase conditional mutual
information by at most one bit by the entropy chain rule, even
for a cross-colour comparison. Requests and returned answers
are determined by public history. A search reply X is determined
by the private record on the probed side and public history.
The drop in mutual information at this history equals I(X ; Y),
where Y is the opposite record including C. This follows by
expanding the drop as H(X) − H(X | U) − H(X | W) for the two
records U,W and using that C is present in both.

From Y we can tell whether the key was safe before this search.
If unsafe, guess the light groups of its opposite-colour pointers
using that side's order and the insertion tapes. If safe, guess
the groups of the pending chain targets using the frozen intervals.
For a chain point use the gap immediately before it. Skip exterior
or heavy guesses. Strict interior containment ensures success.
There are at most two guesses in either case. The decoder never
needs to know which endpoint was chosen for charging.

Under independent draws of X and Y conditional on this history
the hit probability is at most 2^(1−m). Under the joint law it
is at least the conditional probability of a counted charge.
Binary relative entropy therefore pays m−1 bits per expected
counted charge less one bit per search. Telescoping gives

    8h Z ≤ (m−1) Z ≤ J + H(R) + O(n) + L + 2V.

Together with V ≤ 2F and (1) this absorbs both copies of V.
Each search costs O(h), proving the bound.

## An application to groups revealed during the conversation

Suppose a fixed auxiliary program uses previous client answers
and its own comparison bits to choose a different public P before
each request. It need not consult the private searches. Include
all requests in the graph union, even successful ones. Then
H(R) ≤ H(T) + L, since given T the auxiliary replies form a
prefix code, and they determine all public orders. There is one
additive n term for the entire conversation.

For example, suppose there is a hidden partition Z. At each
request all comparisons used for P stay inside groups, and P
settles the within-group dependencies of that particular answer.
There is no requirement to sort a whole group. Every residual arc
crosses groups. In fact a same-group two-step arc i D k P j would
already satisfy i P k P j. Colour whole groups independently and
fairly, so h = 2. If group suborders on opposite unions are
independent given Z and the colours, J ≤ I(Π ; Z), since colours
are drawn independently of Π given Z. More generally add the
conditional mutual information given Z and colours. The cost is

    O(n + L + H(T) + I(Π ; Z))

in the independent case. This permits groups to be identified
piecemeal by earlier answers, with no repeated payment for
untouched keys. The auxiliary program is a hypothesis. Guessing
many wrong partners can introduce cross-group public arcs, and
an arbitrary program reading private probes may have a graph
description much longer than its comparison transcript.

[Lean](../../LinearMatroid/PairedProbe.lean) checks the surviving
target inequalities, transport of a scan obstruction into a
larger graph, and the final absorption. The information calculation
and the construction of the records are written proofs.
