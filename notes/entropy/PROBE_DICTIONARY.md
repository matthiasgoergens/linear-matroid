# The unordered pairs carry almost all the information

[Rank lists](../prices/BRACKET_LISTS.md) allow a hit anywhere in the bracket and give a deterministic comparison reduction with exponentially many guesses per target.

Suppose linear comparisons fail. On the [hard split priors](../rivals/HARD_SPLITS.md)
we can make a linear number of comparisons against a growing sorted
chain and learn arbitrarily many bits per label, for a suitable
linear cost. How much of that information lies in **which pairs
we asked about**?

Almost all of it. Give a decoder the unordered set of pairs, without
directions, chronology, multiplicities, insertion decisions or even
which endpoint was the pivot. The missing entropy of the entire
adaptive transcript is o(n) bits. Even padding the set with O(n)
spurious pairs cannot hide a linear number of bits.

This strengthens [fixed batch replay](PROBE_REPLAY.md). It also gives
a constraint on attempts to convert sequential searches into batches.
A linear list of candidate pairs prepared in advance captures only
o(n) bits of the sequential experiment, however adaptively we select
from it. The list can even use the true optimum.

## The experiment and the bound

Use strict orders with public tie breaks. After a preparation P,
run an adaptive decision tree with binary answer transcript T.
Include all independent algorithm tapes in P. The expected comparison
cost including P is O(n). Assume the queried pairs have a vertex
cover C that can be identified and sorted in O(n) additional expected
comparisons. This includes growing chains and any experiment with
an observable cover of expected size O(n/log n), by sorting at the
end. For example take both endpoints of a maximal matching if the
expected maximum matching size is that small. A constant number of
chains works too, by merging. The algorithm need never use this
extra sort. The cover may depend on its results.

Let D be **any** random dictionary of unordered label pairs, with
E|D|=O(n). For a step i actually reached write

    sᵢ = −log₂ Pr[actual answer at i | P, earlier answers].

We have two bounds on the expected surprise of the covered steps,

    E Σᵢ sᵢ [pair i belongs to D] ≤ I(T ; D | P) + o(n),      (1)
    E Σᵢ sᵢ [pair i belongs to D] ≤ I(T ; D | P,G) + o(n),    (2)

where G is the minimum basis. D need not be observable and can be
chosen after the experiment, even using the input order. The client
itself only has P and its earlier replies. There is no per-target
cap and decisions to stop may depend on the replies.

For full coverage the left side is H(T | P). Thus H(T | P,D)=o(n).
In particular if D is just the graph of asked pairs,

    H(D | P) = H(T | P) − o(n).

For a fixed candidate graph given P and G, (2) already gives o(n)
covered surprise. More generally, sending a short index into a list
of such graphs buys at most the entropy of that index plus o(n)
bits. This concerns the actual steps of the adaptive tree. It does
not bound the entropy of answers to unrelated comparisons in D.

## Compress the directions without a sorted list

We construct a message M with H(M | P,G,D)=o(n). Given P,G,D,M
and the true preceding answers, the decoder can answer every covered
step. The decoder never needs to know the sorted order of C.

1. Run the extra cover procedure for the analysis. By
   [chain sandwich](CHAIN_SANDWICH.md) and the
   [decision price](DECISION_PRICE.md), E|C|=o(n). Indeed for fixed
   accuracy we can certify all but that fraction of n on the chain,
   then let the fraction tend to zero. Send the mask of C.
2. Bracket each x outside C by its tightest two actual comparisons
   with C, with infinite sentinels. Take an independent uniform
   sample S of floor(pn) labels. For a winner use its earliest
   exchangeable outsider in S as representative. For a loser use
   its latest exchangeable winner there. By the
   [bracket lemma](PROBE_REPLAY.md#1-count-neighbours-inside-a-private-bracket),
   for each fixed p>0 only o(n) expected targets have no such
   representative strictly inside their bracket. Indeed for each
   fixed d all but o(n) expected labels have more than d neighbours
   inside, and the miss probability there is at most
   (1−floor(pn)/n)^d. An extremum lies inside whenever any neighbour
   in S does, by the direction of exchange edges. Send the exception
   mask. Use the identity on exceptions and on C.
3. Send S and the multiplicities of chosen representatives on S,
   separately for minima and maxima, excluding identities assigned
   in step 2. Given G this determines the map. An alternative
   eligible assignment with the same multiplicities would have
   the same total rank in the true order, whereas changing even
   one extremum strictly worsens that total. The entropy bill is
   O(pn log₂(2/p)+log n) by stars and bars and the sample mask.
4. Keep every dictionary pair meeting C, and replace both endpoints
   by their representatives. The resulting multigraph has at most
   |D| edges on C, S and the exceptions. **Send just the number of
   times each vertex is the cheaper endpoint**, counting loops once.
   This recovers the cheaper endpoint on every edge. Indeed any
   other assignment of an incident endpoint with those counts has
   the same total true rank as the edgewise minimum. Every changed
   choice strictly increases it. No order of the vertices is sent.

An actual pair has an endpoint in C. If both are in C it stayed
unchanged. Otherwise the target's representative is strictly on the
correct side of the pivot, by the bracket condition. A loop in the
multigraph can therefore only arise from padding. In particular
we need neither a mask for the actual edges nor patch bits for the
queries at high-degree exceptions.

For v vertices and m edges the last counts have at most
binom(m+v,v) possibilities, using at most v log₂(e(1+m/v)) bits
of entropy, interpreted as zero for v=0. The decoder knows the
vertex and edge sets. By concavity use E v ≤ pn+o(n) and E m=O(n).
The chain and exception masks have entropy o(n) by binary entropy
and concavity. First take a limsup after dividing by n, then let
p decrease to zero, or choose p tending to zero sufficiently slowly.
This proves the message bound. The chain and brackets in the proof
are obtained independently of this analysis sample.

## Why even hindsight padding works

At any step condition on the history U consisting of P and earlier
answers. Put Z=(G,D). Given U,Z we know whether the current query
is covered. The expected surprise of its answer given U,Z is the
entropy under that conditional law plus its divergence from the
answer law given U. On covered steps the entropy term is precisely
the information supplied by M. Both terms are nonnegative on all
steps. Sum by the chain rule, padding stopped runs by constants,
as in [masked transcripts](MASKED_TRANSCRIPT.md). This gives

    E Σᵢ sᵢ [covered] ≤ I(T ; G,D | P) + H(M | P,G,D).

Now I(T ; G | P)=o(n) by the hard split property, proving (2).
One cannot simply drop G from the conditioning on the right.

Instead redraw D from its law given P,T, independently of everything
else given those variables. Every term on the left is unchanged in
expectation. The proof applies to this new dictionary too. Now
I(T ; G,D | P) ≤ I(T ; D | P) + I(T ; G | P) by conditional
independence of D and G given P,T. This proves (1) for the original
joint law of P,T,D.

## A quantitative constraint on choosing competitors

Run the [high-surprise search](PROBE_REPLAY.md#4-generating-fresh-answers)
with fixed m≥8. Each noninserting report has conditional surprise
at least m and uses at most m+5 binary probes. The chain has o(n)
expected members. Thus the graph of comparisons alone carries at
least mn−o(n) bits given P. For any O(n)-size dictionary determined
by P,G, only o(n) expected noninserting reports can have **all**
their probes in the dictionary.

There is also a collision test. Given P,G, independently draw a
second run from the conditional law, using a fresh order. Take its
query graph as D. Equation (2) says expected surprise on pairs seen
in both runs is o(n). Equivalently, for any fixed δ>0 the pairs
with conditional inclusion probability at least δ carry o(n)
expected surprise in the first run. The same conclusion follows
by listing those pairs directly, since their expected count is at
most E|T|/δ. A high-information search must keep finding pairs that
are individually unlikely even given the optimum.

## Many bits per target, few bits jointly

For each target x let Lₓ be the **set** of pivot IDs used for its
report in that search. Fix any additional advice Z with
I(T ; Z | P,G)=o(n). It can be obtained by looking at the entire
run. Let X be a uniform random label independent of everything.
Then

    H(L_X | X,P,G,Z) → ∞,
    H((Lₓ)ₓ | P,G,Z) ≤ (m+5)n.

In fact the average success probability of even the best fixed-size
list of guesses for L_X tends to zero. To see this, for each x take
the k most probable sets conditional on P,G,Z, using any public
tie rule. Take D to contain every pair from x to a pivot in one
of its k sets, over all x. This costs at most k(m+5)n pairs, and
I(T ; D | P,G) ≤ I(T ; Z | P,G). Each correct list prediction
on a noninserting report contributes at least m covered bits.
The expected number of hits is therefore o(n) for each fixed k.
Already k=1 gives the entropy claim by Jensen applied to minus
log₂ of the maximum conditional mass. For the joint upper bound
the binary transcript determines every pivot set given P.

This holds even if a guess for each x is a bounded-depth tree
branching on that target's own answers. Expand the tree into the
union of its possible pivots before constructing D. A shared
message of o(n) bits and bounded local feedback cannot reproduce
even a constant fraction of the reports' choices. The large
marginal entropy comes from choices coordinated across targets.

The result does not rule out an adaptive linear algorithm. It
identifies a necessary feature of the particular high-information
experiments on hypothetical hard priors. The next question is how
to exploit their unpredictable pair choices to learn membership.

[Lean](../../LinearMatroid/ProbeDictionary.lean) checks recovery of
the cheaper endpoints from their multiset, including parallel edges
and loops, and replacement inside strict probes. The entropy and
hard-prior arguments are written proofs.
