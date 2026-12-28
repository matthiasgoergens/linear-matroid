# Recovering an adaptive transcript from hidden projections

[Exchange forests](CONTACT_FOREST.md) remove both pair coverage and
the common grouping assumption in the application below.

A mask may hide most of the answers and depend on the input.
A different mask could even lead to a completely different way of
compressing the answers it sees. We can still bound the entropy
of the **full** adaptive transcript.

## 1. A general information inequality

Let X be a finite transcript of an adaptive client, deterministic
given input Π and public data C. Pad with constants to a fixed
length. Given a hidden variable Z, mark some answers covered. The
coverage decision at step j must be determined by C,Z and the
earlier answers, before reading the j-th answer. Assume

* conditional on Π,C, each visited answer is covered with
  probability at least 1/h,
* one random message M suffices to recover the answer to **each
  covered step** given C,Z and its true full history.

Then

    H(X | C) ≤ h [I(X ; Z | C) + I(X ; M | C,Z)].              (1)

In particular H(M | C,Z) suffices in the second term. The decoder
can use uncovered earlier answers for free. It need not be possible
to replay the client from M.

**Proof.** At a step put U = (C, past) and charge the actual answer
its surprisal under the law given U, only when covered. The expected
total is at least H(X | C)/h by coverage and the chain rule.
Given U and Z, at a covered step the expected charge is

    KL(law(answer | U,Z) || law(answer | U))
      + H(answer | U,Z),

where the terms are evaluated at the given conditioning values.
The entropy term equals the information about M there by recovery.
The KL term and the information about M are both nonnegative even
at uncovered steps, so we can sum them over all steps. The chain
rule gives (1). This handles order-dependent masks without treating
the uncovered answers as independent of the mask.

## 2. Project only part of a copy layout

Here is an application to [monotone slots](MONOTONE_SLOTS.md).
Let P be a possibly hidden partition of the n labels into packets
with specified internal orders respected by Π. Let Z include P
and a mask S of labels. Conditional on **Π and P**, require
probability at least 1/h of retaining each individual label and
of jointly retaining each pair from distinct packets. We can
omit pairs in the same packet. For example one can draw whole
packets or independently thin their members.

In the induced order on S, use the nonempty packet intersections
with their induced internal lists. Only these projected packets
need a layout. As in MONOTONE_SLOTS let σ assign them distinct
indices, W be the word of those indices, k the number of projected
packets, c_b the maximum row crossing count for projected size b,
and R = Σ_projected i log₂(2+c_{b_i}). Here b_i denotes projected
size. Set

    D = E_z [log₂(k!) − H(σ | Z=z)],
    B = n + I(Π ; Z) + D + H(W | Z) + E R.

Use empty codes when S is empty. For every matroid there is a
deterministic tree correct on every input with expected cost

    O(h³ B).                                                  (2)

The client does not see P or S. No relationship between the
index assignments of different projections is required. A common
full partition is used to charge queries to external exchanges.
We do not claim the theorem for unrelated groupings on all masks.

## 3. External exchanges survive often enough

Run the same [stopped client](../packets/HIDDEN_PACKETS.md#1-the-algorithm)
on **all** labels. Put g_i equal to the closest full-rank distance
across an optimum exchange from full packet i to any other packet,
using n if absent. Choose a witnessing pair before seeing the mask.
If both endpoints are retained, an exchange with endpoints in S
is available whose projected distance is at most g_i.

In the [one-exchange code](../packets/PACKET_SPAN.md#2-charge-one-actual-exchange-per-packet)
encode the projected σ given Z. Send W and the n full optimum bits.
Use only edges of the **original** exchange graph with both ends in S,
and compute the distances in the projected order. The argument
uses only the known graph and the orientation by winner and loser.
There is no need for the projected optimum to agree with the true
one. Use offset width floor(log₂ n)+1 even though the projected
order can be shorter. Its baseline exceeds log₂(k!) by O(n)
since k log₂(n/k) = O(n). Thus the expected sum of log₂(n/d)
for the nearest such distances d (default n) is O(B). Conditional
coverage of the chosen witnesses now gives

    E Σ_full i log₂(n/g_i) = O(h B).

Applying the collision argument in the full order, the numbers t_i
of levels touching each original packet satisfy E Σ t_i = O(h B).

## 4. Recover the paths, then the terminal graph

Let C be the independent sampling coins and sorted anchors, and T
the stopped paths. Use a fixed public ordering of requests within
each level. The transcript of all requested bits and T determine
each other given C. Mark each bit covered if its label lies in S.
Given Z, the following advice suffices.

* Send W, the t_i and, for each anchor, the number of S labels
  strictly preceding it in the full order. This costs
  O(H(W | Z) + n + E Σ t_i) expected bits. For a projected label
  its projected rank now determines its comparison to each anchor,
  including equality under the client's convention.
* Give the [joint prefix vector](MONOTONE_SLOTS.md#2-the-stopped-paths)
  of length t_i for every projected packet. Projected rank to
  shifted sample count is still nondecreasing. The expected
  additional length is O(n + E R + E Σ t_i).

The advice supplies each covered bit on demand even if only a
single member of a large packet was sampled. By (1),

    H(T | C) = O(h² B).                                      (3)

Here I(T ; Z | C) ≤ I(Π ; Z) since sorted anchors are a function
of Π and independent coins. The mask does not use those coins.

Next let Y give every within-terminal comparison in fixed order
given C,T. Cover comparisons within one full packet automatically.
The other comparisons are covered when both ends belong to S.
Coverage still holds given Π,C,T because the public client is
independent of Z given Π and the coins.

The graph of projected requests has d_i cross-packet incidences
at projected packet i. The same size stops as in MONOTONE_SLOTS give

    Σ log₂(1+d_i) = O(n + Σ_full i t_i).

Use its [short prefix code](MONOTONE_SLOTS.md#3-sorting-the-terminals-using-short-prefixes)
with the projected layout. The proof bounding the sum U of prefix
lengths encodes σ given Z and the sampling coins. It **must send
the entire T**, since the edge lists depend on T. This time we
already have (3). The sorted anchors cost O(n) bits. Send T
conditional on C, then W conditional on Z. The colour cut, incident
edge indices and failed prefix cells are as before. In particular
the comparison between the lower and upper code lengths gives

    E U ≤ O(B + H(T | C) + E Σ t_i) = O(h² B).

Consequently given C,T,Z a message consisting of W and the prefixes
in unary-length format recovers every covered answer of Y at that
cost. Equation (1) conditional on C,T gives H(Y | C,T) = O(h³ B).
The path simulator and terminal posterior insertion prove (2).
As before, unweighted and prior computation is free. Almost sure
correctness on the finite domain permits fixing a tape by averaging.

## 5. Example

Choose a fixed family of about √(a!) permutations of a names
uniformly at random without replacement and take the uniform
distribution on that family. The [random sparse prior calculation](PROJECTED_PRIORS.md#the-random-sparse-prior)
gives, with high probability over the family, mean deficit at most
one bit on a random quarter of the names. Use this same permutation
for all passes through the names, skipping exhausted copies. The
fixed multiplicities can be unequal. Take S to consist of all copies
of that random quarter. The projected layout word is described
by a composition, the rows are monotone and pair coverage is constant.
Thus (2) gives O(n) expected comparisons. For average multiplicity
growing more slowly than log a, the full name permutation deficit
is superlinear in n. This separates the deficit charges for the
natural full and projected descriptions.

[Lean](../../LinearMatroid/MaskedTranscript.lean) checks the nonnegative
step accounting, distance monotonicity and three-stage overhead.
The information identities and algorithm are written proofs.
