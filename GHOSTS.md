# Ghosts: do not relocate a displaced label

A proposal for removing the relocation cost that keeps
[CHANNEL_RAMPS](CHANNEL_RAMPS.md) at O(n log log n). Written against
9546784. In the terms of the later [CHANNEL_RETENTION](CHANNEL_RETENTION.md)
it is aimed at the bill D, which is all that separates that note's
O(n log log log n + D) from a nearly linear bound. It has one exact lemma, checked by brute force, and an
accounting sketch with named gaps. It is **not** a proof of a linear
bound. Labels as in [DEVIATION_MASS.md](DEVIATION_MASS.md): "exact",
"derived", "sketch", "gap".

## 1. What goes wrong today

By [DEVIATION_MASS §7](DEVIATION_MASS.md#7-the-last-factor-is-a-relocation-cost),
following a label along its likeliest path costs O(1) comparisons per
unit of deviation mass. The factor B = log₂(1/a) is paid only after
a label has left that path, to find which of about 1/a sibling
subtrees it went to. The [displaced pairs](DEVIATION_MASS.md#2-one-factor-b-is-intrinsic-to-paying-by-entropy)
show that a client which relocates every such label pays
Θ(n log log n) on a prior of exact cost n/2.

A displaced label rarely needs its place. It needs its order relative
to the few labels it can exchange with.

## 2. The ghost lemma

(Exact. Standard composability and two-sided filtering, as in
[SAMPLE_CUT](SAMPLE_CUT.md). Stated here for an arbitrary set. The
inclusions and the count λ are already in [QUOTIENTS.md](QUOTIENTS.md)
section 2 and [MINORS.md](MINORS.md).)

Let N be a matroid on X with a strict order and minimum basis G. Let
Γ ⊆ X be any set, the **ghosts**, and call X − Γ the natives. Put

    G₁ = G(N ∖ Γ),        G₂ = G(N / Γ),        K = G₁ − G₂.

Then

1. G₂ ⊆ G − Γ ⊆ G₁.
2. |K| = λ(Γ) = r(Γ) + r(X − Γ) − r(X) ≤ |Γ|.
3. G = G₂ ∪ G(R) for the **residual** R = (N / G₂) | (Γ ∪ K), an
   ordinary minor on at most 2|Γ| labels, under the true order.
4. G = G(N | (G₁ ∪ Γ)), and G₂ = G((N / Γ) | G₁).

So once the natives are solved without the ghosts, every native
outside K is decided, and the ghosts are decided by an instance on
the ghosts and at most as many natives. Nothing has to be known about
where a ghost lies among the other natives.

Item 4 says K can be read off from G₁ alone. It needs the order of
G₁ only where the contraction by Γ makes it matter.

## 3. The scheme

(Sketch.) Work in an interval node v with its conditional prior.

* **Homers.** A label is a homer at v if some descendant w of v holds
  it with probability at least 1 − ε. Take w deepest. Test membership
  in w by two comparisons with its boundaries. A label that passes
  moves to w. A label that fails becomes a ghost of v. It is known to
  lie in v, outside w, on a known side.
* **Balanced labels.** The others have minority probability above ε
  at the split of v itself. Ask them for their branch as now.
* **Natives first.** Delete the ghosts of v. The natives of v are all
  located below v, so N ∖ Γ splits into the interval minors of the
  ghost-free order and the client continues in them.
* **Residual.** With G₁ returned, form K and the residual R of the
  lemma. Solve R as a new instance under its posterior.

In R the natives K are few and already ordered among themselves. A
ghost that was one of k equally likely siblings away is now one of at
most |K| + 1 gaps away, and only relative to labels it can exchange
with.

## 4. Accounting

(Sketch.)

* A label is tested once per jump and a jump fails with probability
  at most ε, so it makes O(1/ε) tests before it fails or finishes.
* A label becomes a ghost **at most once per instance**. The residual
  at v decides it for good, because interval minors compose.
* The residuals of one instance have total size at most twice its
  number of ghosts.
* If at least a fraction κ of the labels of every instance finish
  without becoming ghosts, the per-label cost t satisfies
  t ≤ c + (1 − κ) t′ with t′ the cost in the residuals, hence
  κ t ≤ c when the same bound holds there.

The third and fourth points are in [Lean](LinearMatroid/Ghosts.lean)
as arithmetic. The lemma was checked on 800 random binary matroids
with up to nine labels, every ghost set, 111,344 cases, by
[check_ghost.py](check_ghost.py).

**Displaced pairs.** One jump to the home leaf with ε = 1/2. A pair
with both labels home is compared there. A native whose partner left
wins among the natives. A ghost whose partner is a native has that
partner as its whole circuit in G₁, and one comparison decides both.
Two ghost partners form a residual of two parallel labels. Total
2n + n/2 comparisons and no errors, against n log₂ L/2 bits for the
relocating client.

## 5. Why this could remove a logarithm and not just move it

(Sketch.) The factor B in the local theorem is log₂(2/θ) for the
entropy density θ of the split. It is large only when the split is
nearly known. In a residual the natives carry no entropy and the
ghosts carry order information relative to K at constant density. If
that density is bounded below, CHANNEL_RAMPS applies there with
B = O(1) and charges O(g + u), with no logarithm.

So the intended division of labour is: nearly known splits are never
asked, only tested, and the labels that fail the test are compressed
into instances where splits are balanced.

**Compression principle.** (Derived from the lemma. The use in the
client is a sketch.) At any node let Γ be the labels whose side at
the split is not yet determined, after the tests. The others split
for free, and the residual has at most 2|Γ| labels. So the local
theorem can always be applied to an instance in which at least half
the labels are uncertain. Its density is then at least half the
entropy per uncertain label, not the entropy per label of the node.
A node with m settled labels and m/L labels carrying one bit each has
θ = 1/L and B = log₂(2L) today. After compression it has θ ≥ 1/2.

In the client of CHANNEL_RETENTION the remaining bill is charged
O(B g) with B = log₂(2/θ). With compression before every split, B is
the logarithm of the inverse entropy **per uncertain label**. Rare
independent deviations then cost O(g). What stays expensive is a
split whose uncertain labels are many but strongly correlated, which
is gap 6 below.

**Cost in one line.** (Sketch.) Tests cost O(1) per unit of deviation
mass followed, and a label is followed only until its first failure,
so by optional stopping the expected mass followed is at most one per
label and instance. The ghost client pays O(1) where the relocating
client pays B, for each unit of deviation mass followed before the
label is predicted or decided.

## 5a. One residual per round

(Sketch. Simpler than section 3 and it narrows gaps 3 and 4.)

The lemma holds for any ghost set, so the ghosts of all nodes of one
instance can be taken together. A round is then:

1. Run the client on the instance. A homer that fails a test is
   deleted from every node below the one where it failed. The labels
   never deleted are the natives. Their run is an ordinary client run
   on N ∖ Γ and returns a prediction of G₁.
2. Compute K by greedy on G₁ in N / Γ. Only the order of G₁ is used.
   It is known between terminal cells. Inside a cell it is a matroid
   problem on that cell, solved once with the same small solver that
   [CHANNEL_RETENTION](CHANNEL_RETENTION.md) already uses for leaves.
   Each cell is touched once per round.
3. The residual on Γ ∪ K, with the posterior as its prior, is the
   input of the next round.

To keep a fixed fraction of the labels out of the residual one can
cap the tests of a label at total failure probability 1/4 and retire
it to the residual unharmed when the cap is reached. Then a round
costs O(size) and every label still undecided has followed a fixed
amount of deviation mass. The number of rounds a label takes part in
is its deviation mass before decision, up to a constant. So

    cost = O(∑ over labels of (1 + deviation mass before decision)),

and the same sum is what the relocating client pays with a factor B.

For rare deviations of comparable probability, T ≈ V B at a node of
deviation mass V. The local theorem of CHANNEL_RETENTION then reads:
either g > c′V, or Ω(V B) labels are predicted. Summing with the
variance and disjointness budgets gives ∑ V = O(n) over the whole run
of **that** client. If the same holds for the rounds here, the cost
is linear on such priors. It covers the displaced pairs and both
examples of [CHANNEL_MARGINAL](CHANNEL_MARGINAL.md) §§6–7, where a
comparison inside each pair is what the current tests cannot see.

Not shown: that the local theorem may be applied in a round, where
the mask of a node is known only for natives. And nothing here
addresses minority probabilities of very different sizes in one node.

## 5b. Where prediction has to come from

(Derived as a case analysis. The two lemmas it asks for are open.)

Tests alone are not enough. Without a cap, a label whose likeliest
path carries deviation mass D fails with probability near one when D
is large, and the next round starts from the posterior with nothing
finished. With the cap of 5a the cost is n times the mass a label
follows before it is decided. The relocating client keeps that mass
at O(1) per label because it predicts and removes labels at every
level, and its prediction needs the mask of the node, including the
side of every label that left its path.

In a round the mask is known exactly only where a jump starts. One
more comparison per ghost gives its side at that node. At the k − 1
levels inside the jump it is unknown for the ghosts. Applying the
local theorem only at the start of each jump predicts Ω(V B) labels
for a node of one-level mass V, against tested mass kV. That is too
little by the factor k/B.

So take the whole jump as one split. Its mask is the chain of prefix
masks at the 2^k boundaries below the node, entropy about V_F B for
tested mass V_F, and three cases can be told apart from the prior
before any comparison.

* **P.** The chain explains little variance, at most c V_F. Then
  relocate the ghosts, for V_F B bits, and predict. This needs the
  local theorem for a chain of prefixes, predicting Ω(V_F B) labels.
  The cost is linear in the labels predicted. (Open: the multiway
  local theorem. Every mask in the chain is a prefix, so the slack
  identity holds for each. I have not checked the channel argument.)
* **I-a.** The flags alone explain variance at least c″ V_F. Test,
  do not relocate, and charge the tests to the variance budget.
* **I-b.** The chain explains at least c V_F but the flags do not.
  The information is in where the ghosts went, and relocating them
  is exactly what costs B per unit of variance today. Here the
  ghosts go to the residual, where they are few and the local
  theorem runs at constant density. (Open: a budget. The tests at
  this node have to be charged to variance that is only consumed
  later, in the residual, and that variance is not part of one
  telescoping sum with the round that created it.)

**What a first study of case P found.** (An independent reader, by
reading the channel proofs and checking the finite steps on 400
random binary matroids with two or three nested prefixes. Stated
confidence about 75%. Not written out as a proof.)

* A chain version of the local theorem does hold. Let Xᵢ count the
  prefixes containing label i, T = H(X), θ = T/m and
  B′ = log₂(4K/θ) for K prefixes. If g ≤ cT/B′ then given the chain
  one can predict u labels with E u ≥ Ω(T/B′) and the usual errors
  and block sizes. The slack identity J(X) = ∑ₖ r(Aₖ) = X·1_G holds
  for any family of prefixes, and the channel, time, spectral and
  score-window steps use only the covariance and the score gap.
* The strengthening to E u ≥ Ω(T) of CHANNEL_RETENTION is **not**
  established for chains. Its occupation bound is specific to bits.
  Ω(T) distinct labels is false for chains in general, since T can
  exceed m.
* So as it stands case P predicts Ω(V_F) labels for V_F B′ bits. That
  is B′ per predicted label, the same logarithm again. Case P needs
  either the retention step for chains in the rare regime, or a way
  to predict from the flags without relocating.
* In the single-prefix theorem m may be replaced by the number of
  labels whose bit is not determined. Determined labels have zero
  covariance rows, zero width and are never active, and every use of
  m in the proof counts nonzero rows or variance. This supports the
  compression principle of section 5 without the ghost lemma.

**The flags are a prefix of a modified order.** (Derived. This
replaces case P and does not need the chain theorem.) At a node v
let σ̂ be the true order of v with every ghost of v moved, stably,
after all natives of v. Then

* the natives of v form a prefix Â of σ̂, and Â is exactly what the
  tests reveal;
* the minimum basis Ĝ of σ̂ meets the natives in G(N_v ∖ Γ_v), the
  target of the natives' run, and a ghost in Ĝ is a true winner;
* any comparison inside a block is available. Two natives or two
  ghosts compare as in the true order, and a ghost follows every
  native.

So the single-prefix local theorem of CHANNEL_RAMPS and
CHANNEL_RETENTION applies verbatim to the node with the law of σ̂ and
the prefix Â. Each tested label fails with probability about ε, so
T̂ ≈ V_F log₂(1/ε) and, counting only uncertain labels, B̂ = O(log₂(1/ε)),
a constant. With ĝ the variance of membership in Ĝ explained by the
flags:

    ĝ ≤ c′ V_F   ⟹   Ω(V_F) labels predicted from the flags alone,
                     few errors, comparisons inside small blocks.

No ghost is relocated. This is the prediction step that 5a lacked,
for the target G(N ∖ Γ) of the natives' run.

**What is still missing for the count.** (Gap.) The other branch,
ĝ > c′V_F, has to be charged to a variance budget. But the target
moves. Each jump deletes new ghosts and changes the natives' answer
on up to λ(Γ_new) labels, which can raise the potential by as much as
the jump gains when c′ < 1. With the cap of 5a the expected number of
failures per label and round is below 0.29, so the damage per round
is bounded, but that alone does not bound the number of rounds. What
is needed is an account of the jumps where a constant fraction of the
ghosts displace natives. Those natives are the set K. They are not
decided by the round and reappear in the residual.

Case I-b is the one the displaced pairs and both examples of
CHANNEL_MARGINAL fall into when a ghost's partner is also a ghost,
and case I-a when it is not.

## 6. Gaps

1. **Fraction that finishes.** (Gap, the main one.) Point four needs
   the expected deviation mass followed per label to be bounded, so
   that a constant fraction of labels never fail. With homogeneous
   minority probabilities this follows from T ≈ V B and the local
   theorem, V ≤ O(g + u). In general it needs a local theorem stated
   in deviation mass, as in DEVIATION_MASS §4. Without it the
   recursion does not close.
2. **Density in the residual.** (Gap.) A ghost can have a likeliest
   gap among K again. Then it is a homer of R and may fail again
   there. Each failure moves it to a smaller instance, but I have no
   bound on the number of rounds other than through gap 1.
3. **Finding K.** (Gap.) Item 4 of the lemma needs greedy on G₁ in
   N / Γ. The client knows the order of G₁ only between its terminal
   cells. The comparisons needed inside cells have to be charged.
   The same issue decides whether the recursion closes at all. The
   natives' instance and the residual have n + |K| labels together,
   so a bound of the form t·(size) for both does not sum. The labels
   of K must cost o(1) each in the residual, which they do only if
   their mutual order is already known there. With terminal cells of
   bounded size this holds. With cells solved by a recursive solver
   and never sorted, it needs an argument.
4. **Targets at different depths.** (Gap.) Homers of one node have
   different targets. The natives must still form interval minors.
   Treating a homer as sitting at its target and running the node
   order parent before child should work, but is not written.
5. **Approximate natives.** (Sketch.) The client returns a prediction
   of G₁. A changed ground set of the instance in item 4 moves its
   answer by at most one exchange per changed label, so errors add.
   This needs the [one-fixing](SCORE_WINDOWS.md#a-sharper-consequence-for-arbitrary-matroids)
   argument for insertions.
6. **Correlated balanced labels.** (Outside this note.) Packets with
   fair marginals and small joint entropy still have large B in the
   local theorem. That logarithm comes from the choice of one
   spectral scale and is not a relocation cost.
7. **Leaves and block sorting.** See
   [DEVIATION_MASS §6](DEVIATION_MASS.md#6-the-two-sorting-terms-are-not-a-floor).
   Tests would have to be lazy across the nested scales, or a label
   that never deviates pays two comparisons at each of log* n depths.

## Verification scope

[Lean](LinearMatroid/Ghosts.lean) proves items 1 and 2 of the lemma
for every rank function in the interface of `Cover`: a native global
winner wins with the ghosts deleted, a native that wins with the
ghosts contracted is a global winner, greedy in the contraction fills
the rank above Γ, and the two counts differ by the connectivity of Γ.
It also checks two inequalities of section 4. Items 3 and 4, the
composition through the residual, are checked only by exhaustive
enumeration on small binary matroids. Sections 3 to 5a are sketches.
