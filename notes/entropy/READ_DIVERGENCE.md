# Charge departures from a bounded-sharing model once

Let Q be an order law with a numeric realisation satisfying
[the moment inequality](READ_LIMIT.md) with constant r.
For **any** prior P on the strict orders of **any** n-label
matroid there is an exact comparison tree of expected cost

    O_r(n + D),          D = KL(P || Q) in bits.

There is also a single randomised solver depending only on Q and
the matroid, with this bound under every P, including priors chosen
after the solver is published. In fact for a constant C_r the
expected comparison count c(π) over its coins satisfies

    Q{π : c(π) ≥ C_r(n+t)} ≤ 2^(−t)      for t ≥ 0.

This tail concerns the mean cost on each order. The result gives
a sufficient condition for the unrestricted conjecture. It would
suffice to fit **every** prior to such a reference at divergence
O(n), with r bounded. This particular condition has limitations
discussed below.

## 1. The change of law problem

Assume finite D. Conditional on the target order use the reference
conditional distribution of numeric keys. This lift has divergence
D as well. Keep all bins, flags, w_ij and graphs defined under Q,
and use the target posterior of the lifted keys to design the pilot
searches, still scoring gaps by the reference marginal masses.
The excessive-hit proof only uses the posterior of the anchor bins
and still costs O_γ(n) in expected weighted charges.

The difficulty is the discard in section 3 of READ_LIMIT. Few keys
under Q have many realised flags. Under P the **same rare event**
might affect many targets at once. Discarding them one at a time
could spend D many times. Instead retain all targets and bound
the intermediate cases by two messages.

Write A=Σ ms as before. Use J ≥ 2048r bands, still with disjoint
[β,Rβ), and an upper limit on all β to be chosen. For each graph
take just the intermediate charges on small source groups, after
the crowded and excessive discards. These have a realised flag
and 2^(−Rβm) < w_ij ≤ 2^(−βm). Direct each from the charged
target i to the inherited source j. Each target pays at most
twice per graph at a stage.

For each graph and stage, call a source popular if it receives at
least K₀=128r such charges including both orientations. Otherwise
call it sparse. The size K of propagated groups is a separate
constant which can be much larger.

## 2. Popular sources within one graph

Write U for their total incoming charge weight in this graph.
Retain one last charge per target and the heavier orientation,
saving weight at least U/8. Use the common message in section 4
of [bounded sharing](READ_LIMIT.md). Send in addition every
needed source report once per source per stage. Its cost is
≤ 2U/K₀ since every sent report comes from a popular source.
The decoder knows the requested positions from the common message.

Now all tests are single-key events of probability ≤ 2^(−m/2).
Under Q a particular message has negative log probability at least
U/(16r) by the moment inequality. This is a pointwise inequality
on the encoding path even if U itself cannot be decoded. The
cross-entropy of any message under P against its Q law is at
most its P mean prefix length plus D by data processing, also
when conditioning on an independent tape. Thus

    E_P U/(32r) ≤ D + E_P common length.

Take all β small enough, K,m₁ large enough and γ small enough
in the common length estimate (4) that

    E_P U ≤ O_r(n+D) + E_P A/64

for each graph. We can first set R as in READ_LIMIT, then choose
the top band small enough, then tune the remaining constants for
the smallest band.

## 3. Many sparse arrows require many distinct sources

At a stage unite the sparse intermediate arrows of all J graphs.
Let e be their count with multiplicity. No pair (i,j) occurs
more than twice, by disjoint bands. A destination is incident to
at most J K₀ arrows. Put p=1/(2J K₀). There is a set I of active
targets such that the number a of distinct destinations reached
from I satisfies

    a − 16r |I| ≥ p(e/4 − 16r s).                            (1)

Indeed sample targets independently at rate p. Each destination
with l distinct neighbours is reached with probability at least
lp/2 by the first two inclusion-exclusion terms. Sum and use
Σ l ≥ e/2. Choose a maximising set by enumeration in the proof.
No algorithm must observe the actual flags.

Sum over stages and put

    F = Σ m e,     G = Σ m (a − 16r |I|).

The empty set is available, so we can take G nonnegative.
By (1), G ≥ p(F/4 − 16r A).

## 4. A short message for the distinct sources

Send just the active fates and the subsets I at every stage, in
O(Σ s) bits. Their lengths are known recursively. No arrow IDs,
pilot history, bins or values of a are sent. We show for each
realised message that its Q probability is at most 2^(−G/(32r))
when the subsets maximise (1), once G itself is included.

Fix candidate bin values v_i for all selected targets at each
stage. At scale m count a key j as a hit if for **some** i in I,
i ≠ j, its conditional probability under Q for that v_i is at
least 2^(−m/8). This test is a function of j's key alone. For
fixed bins the sum over all j of hit probabilities at this scale
is at most

    8r |I| 2^(−m/8)

by the bound on σ in section 1 of READ_LIMIT. Let Y_j be the
largest hit scale for key j, zero if none. By (1) of READ_LIMIT,

    log₂ E_Q 2^(Σ Y_j/(16r))
       ≤ (log₂ exp(1))/r · Σ_j Σ_m 2^(m/16) Q{j hits at m}
       ≤ 8 log₂(exp(1)) Σ_m |I| 2^(−m/16),

Here the inequality
2^(Y_j/16) ≤ 1 + Σ_m 2^(m/16) 1_{j hits at m} avoids independence
across stages. The last display is at most Σ m |I|/8 for large m₁.

On the true bin assignment each counted destination is a hit.
Doubling gives Σ Y_j ≥ Σ m a/2. Thus for fixed fates and subsets,

    Q{these data and G ≥ t} ≤ 2^(−t/(32r)).

Indeed use Markov at Σ Y_j ≥ (t+16r Σ m |I|)/2, then take a union
over the 2^(Σ m |I|/4) bin assignments. The allowance of 16r per
target covers both this union and the moment overhead.

For the message probability bound explicitly append G in fixed
length O_r(log(n+1)) bits. It is an integer and at most O(n log n)
by the geometric sum and a ≤ n. This gives exactly the needed
pointwise bound. By the same cross-entropy argument,

    E_P G ≤ O_r(n+D+ E_P A/m₁).

Consequently

    E_P F ≤ 64r E_P A + O_{r,J}(n+D+ E_P A/m₁).

## 5. Finish

Average the sparse estimate over J and increase m₁ if necessary.
Some graph loses at most O_r(n+D)+E_P A/16 expected weight to
sparse intermediate charges. Its popular loss is bounded by
section 2. The discard coefficient is therefore smaller than
1/8. With W the remaining weight for this graph, (3) of READ_LIMIT
holds with O_r(n+D) overhead. Its remaining message estimates are
unchanged except that D must be added to the upper bound on common
length when paying for surprisal. Thus E_P W ≤ E_P A/16 + O_r(n+D).
Absorption proves the claim.

Finally consider the finite game of mixtures of exact comparison
trees (prune repeats) against priors supported on the support of Q.
The payoff is mean cost divided by C_r minus KL(P || Q). It is
linear in the mixture and continuous concave in P. Finite-dimensional
convex minimax and the prior bound give one mixture with payoff
at most n on every P. Equivalently

    Σ_π Q(π) 2^(c(π)/C_r) ≤ 2^n,

as follows by taking P proportional to the summands. Markov gives
the announced tail. All trees are correct also off the support.

## A limitation for all references satisfying (1)

Partition the labels into lists of sizes a_j. Under P let σ_j
be the induced suborder in list j. For any Q satisfying (1),

    KL(P || Q) ≥ (Σ H(σ_j))/r − H((σ_j)_j) − 4n.                    (2)

For a list of size a, divide its *average reference marginal*
into a consecutive equiprobable bins. Write p(i,v) for key i's
reference probability of bin v. Each column sums to one. For
a specified order σ put

    Z(σ) = Σ_{v₁≤...≤v_a} ∏_l p(σ(l),v_l).

For fixed bin sequence, summing over permutations gives at most
one by allowing repeated labels independently. There are at most
4^a sequences. Thus Z/4^a is a subprobability on orders and
E_P[−log₂ Z(σ)] ≥ H(σ)−2a. On the other hand a particular tuple
of suborders forces some nondecreasing sequence in each list. Each
combined assignment has probability at most ∏_j Z(σ_j)^(1/r)
by (1) on the individual bin tests. Union over ≤4^n assignments,
average negative logs and subtract the joint entropy of the
tuple. Data processing from the complete order proves (2).

In particular take b=2r consecutive copies of one uniform
permutation of a names, n=ab. Then (2) forces divergence at least
log₂(a!)−4n, superlinear for growing a at fixed r. No fixed r
gives the universal linear fit. The [block solver](BLOCK_ANCHORS.md)
handles these orders for fixed b by grouping corresponding copies.
The obstruction concerns this sufficient condition alone.

[Lean](../../LinearMatroid/ReadDivergence.lean) checks the
inclusion-exclusion estimate given its two-term expression,
thinning and scale arithmetic, absorption and tensor summation.
The probability, divergence and minimax arguments are written proofs.
