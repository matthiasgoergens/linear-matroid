# Adaptive minimum bases with bounded rank defect

How far can a request depart from ordinary selection? Let M have
rank r and write

    Δ(M) = max_X (min(r, |X|) − rank_M(X)).

Equivalently, this is the maximum number of replacements needed
to turn an arbitrary r-set into a basis. Indeed a smaller set can
be enlarged to size r without decreasing its nullity, and a
larger set can be trimmed to size r without increasing its rank.

**Theorem.** The [adaptive selection theorem](COCIRCUIT_PROBE.md)
also allows requests with Δ(M) ≤ s for any fixed s. For a known
prior on a strict key order Π, a deterministic client can request
exact minimum bases on arbitrary overlapping subsets, adaptively
using previous answers. Write T for the finite answer transcript.
The expected cost of the whole interaction is

    O_{s,d,h}(n + H(T) + I(Π_A ; Π_B | C)) comparisons.

Here C is a hidden two-colouring with sides A,B. Given each order,
call two labels near if their conditional probability of separation
is less than 1/h. Each label has at most d near labels including
itself. Take h ≥ 1 and d ≥ 1. The solver can use the joint law
but never sees C. It is correct on every order. All computation
apart from key comparisons is free.

For example, independent weights with continuous laws allow
independent fair colours, d = 1 and h = 2, and zero information
term. Even a hidden partition into bounded groups with conditional
independence across groups works under the information bound in
[the earlier theorem](COCIRCUIT_PROBE.md#result). There is no
charge per request. Simply requesting the cheapest r keys first
could disclose extra information every time, even if only one
replacement is needed.

The defect bound includes uniform, paving and dual paving matroids.
In fact girth at least r−s+1 suffices, and duality preserves Δ by
complementing X. Deletion cannot increase Δ since the total rank
can only fall. Contraction follows by duality. We can split direct
sums into requests for their summands without changing transcript
entropy, mixing these requests with the earlier bounded circuit
and cocircuit cases. Measure defect on the requested ground set,
excluding unused keys.

## The local claim

Work at a positive-probability comparison history where the current
answer is not forced over all consistent orders. Let G denote the
true optimum. An exchange is a pair i in G and j outside G such
that G−i+j is a basis. Necessarily i precedes j in truth.

Use the [raw intervals](PAIRED_PROBE.md#the-algorithm) of the common
point chain. Each key is a point or lies strictly between its two
bounds. Put its lower slot just above the lower bound before all
interior keys, and its upper slot just below the upper bound after
all interior keys. A point uses its actual position twice. Break
slot ties by label. If an exchange winner comes later by lower
slot than its loser, it lies strictly inside the loser's interval.
If the loser comes earlier by upper slot, it lies strictly inside
the winner's interval.

Call a label **quiet** on a particular order if its raw interval
contains no exchange neighbour outside its near list. Points are
always quiet. Near lists can depend on the order. All probabilities
below are posterior probabilities at this history.

**Claim.** For a constant ρ > 0 depending only on s,d, either

1. some publicly incomparable pair is an exchange with probability ≥ ρ, or
2. some label has probability ≥ ρ of failing to be quiet.

The main difficulty is that a small number of mistakes can be
spread over arbitrarily many labels. We will show that if the
second alternative fails, one exact basis has appreciable mass.

Use the following constants, chosen for simplicity.

    t = (s+1)(d+1)                 α = 1/(16t)
    M₀ = 2(t + ceil(2s/α))         u = (s+1)(d+s+1)
    δ = 1/(16(u+s²+1))             β = 2^(−M₀−1) δ^(2s)
    ρ = min(α/2, βδ).

The structural observation is that if X ⊆ G and Y outside G
have no exchanges between them, then

    min(|X|, |Y|) ≤ s.                                      (1)

Every fundamental circuit of a member of Y avoids X, so G minus X
spans Y. The union of these two sets has rank r−|X|. Its defect
gives (1).

In fact **Δ equals the largest side of an empty square in an
exchange graph, maximised over all bases**. For the converse take
an r-set S attaining Δ, extend a basis I of S to a basis B of M,
and look at B minus S versus S minus B. Both have size Δ. No
exchange is possible across them since I already spans S. The
quantifier over bases matters. For instance start with r independent
vectors and add r copies of their sum, for r ≥ 2. At the starting
basis the exchange graph is complete, yet the copies have defect
r−1. Thus a check at a single tentative basis could miss the whole
obstruction.

### 1. Locate two large groups

Assume alternative 2 fails. Put labels of win probability at least
1−α in H and those of win probability at most α in L. Let N be
the ground set size.

Among the first max(0,r−t) labels by lower slot, at most s quiet
labels lose on any order. Otherwise take s+1 of them. At least t
winners lie outside the prefix. Discard those near any of the
chosen losers, leaving at least s+1 winners. Any exchange across
these two sets would put a non-near winner inside a quiet loser's
interval, contradicting quietness. This violates (1).

Each prefix label outside H loses quietly with probability greater
than α−ρ ≥ α/2. Hence at most 2s/α prefix labels lie outside H.
By reversing the order and dualising, the last max(0,N−r−t)
labels by upper slot have at most 2s/α exceptions to L. Thus
at most M₀ labels lie outside both groups.

### 2. Bound the number of mistakes simultaneously

Take the last t members of H by upper slot, or all if fewer.
Except with probability at most t(α+ρ), all tested members win
quietly. Then at most s members of H lose anywhere. Indeed s+1
losers must all have earlier upper slots. Discard tested winners
near them and use (1) again, this time with the losers inside
the winners' intervals on any exchange. Dually the first t of L
by lower slot control gains in L.

With probability at least 1−2t(α+ρ) ≥ 1/2 we therefore have

    |H minus G| ≤ s,     |L ∩ G| ≤ s.                        (2)

### 3. Condition away frequent mistakes

Restrict to (2) and the most likely joint membership pattern of
the middle labels there. This retains posterior mass at least
2^(−M₀−1). While an unfixed H label loses or an unfixed L label
wins with conditional probability at least δ, condition on that
mistake and fix the label. Each step uses one of at most 2s
mistakes on every surviving order. The final event has mass ≥ β.

Contract fixed winners and delete fixed losers. Reuse H,L,G,r for
the residual groups, optimum and rank. The residual optimum is
the restriction of the original one since every completion adds
the same fixed winners. Every residual exchange lifts to an
original exchange. Keep the original slots and near lists. Thus
each remaining label has conditional mistake probability below δ
and conditional probability of failing quietness at most ρ/β ≤ δ.
The conditioning is only in the proof. The solver performs no
extra tests, and the law of C given Π has not changed.

### 4. The predicted set is a basis

If H contains a circuit, take its last u members by upper slot
(or all if fewer). With positive conditional probability all
these members win quietly, by the union bound 2uδ. They cannot
be the entire circuit. Each tested winner i has an exchange with
a losing member of the circuit. Indeed the other circuit members
span i, so some one of them lies outside the closure of G minus i.
That member must lose. All such losers have earlier upper slots,
and there are at most s by (2). Together their near lists cover
at most sd < u tested winners, contradicting quietness.
Dually L is independent in the dual. Since H,L partition the
residual ground set, H is a basis.

### 5. Disjoint corrections would cost too much rank

Suppose the conditional probability of G differing from H exceeds
1/2. Fix U to be the last u members of H by upper slot (or all
if fewer). Choose s+1 orders with G differing from H, all of U
winning quietly, and pairwise disjoint nonempty gain sets

    Yₐ = Gₐ minus H.

Indeed at each choice the previous gains involve at most s²
labels of L. Avoiding them and requiring U to win quietly
excludes probability at most (s²+2u)δ < 1/2. If U is all of H
this is already impossible.

In scenario a pick any lost iₐ in H and take its fundamental
circuit in Gₐ plus iₐ. It contains a gain since H is independent.
It contains at most d members of U. Each such member exchanges
with iₐ, whose earlier upper slot forces nearness by quietness.
Remove from U every member appearing in any chosen circuit.
The remaining U′ has size at least

    u − (s+1)d ≥ s(s+1) ≥ Σₐ |Yₐ|.

Now (H minus U′) together with all gains has size at most r and
contains every chosen circuit. Each circuit has a private member
in its own gain set since these sets are disjoint. Deleting one
private member per circuit preserves rank, as each is spanned by
the remaining members of its circuit. This gives nullity at least
s+1, impossible at size at most r. The lost labels iₐ need not
be distinct.

Consequently the residual H is exact with conditional probability
at least 1/2. Restoring the fixed winners gives a specific original
basis of posterior mass ≥ β/2 ≥ ρ. If all its exchanges were
publicly ordered, every consistent order would return it. Indeed
each outside element would be spanned by earlier basis elements
when greedy reaches it. Hence some exchange is incomparable,
proving alternative 1.

## From the claim to the comparison bound

Enumerate posterior possibilities to choose either available rule.
In case 1 probe each nonpoint endpoint once and compare directly
if still incomparable. In case 2 probe the chosen key once.
Return answers only when forced, and sort on a zero-mass history.
A direct comparison affects the public order alone. Only a key's
own probe can narrow its raw interval. Each round probes at least
one key and the finite chain search bound ensures termination.

For clarity, use the [same accounting](COCIRCUIT_PROBE.md#paying-for-the-two-rules)
with c = 2h/ρ and m = ceil(8c)+1. Let F₁,F₂ be expected round
counts, W₁ the expected count of actual crossing pairs in case 1,
and W₂ that of probes containing a crossing exchange neighbour
in case 2. Case 1 never repeats a pair. In case 2 pick a witness
given Π before drawing C. Thus

    ρF₁ ≤ dn + hW₁,        ρF₂ ≤ hW₂,
    V ≤ 2F₁ + F₂ ≤ 2dn/ρ + c(W₁+W₂)

for the expected probe count V. Use the union of actual crossing
exchanges determined by T,C throughout. The frozen interval and
information bounds from the linked proof give

    W₁+W₂ ≤ 3n + Z₀,
    (m−1)Z₀ ≤ I(Π_A ; Π_B | C) + H(T) + O(n) + 3V.

Absorb 3V/8. Each probe costs O(m) comparisons. To mix with the
earlier rules take the larger common c before choosing m.

[Lean](../../LinearMatroid/DenseProbe.lean) checks the rank charge
for private redundant elements, the numerical defect contradiction,
the rectangle and slot inequalities, and parts of the counting and
conditioning argument. The construction of the circuits, posterior
argument and adaptive algorithm remain written proofs.

The constant deteriorates rapidly with s. In particular this
argument gives no uniform linear bound for growing defect or
arbitrary priors. Step 5 uses the bound even for sets built from several
different orders. It rules out many disjoint corrections even when the
lost labels keep repeating.
