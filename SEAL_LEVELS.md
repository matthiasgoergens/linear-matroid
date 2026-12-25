# What the levels of SEAL cost, and what a linear algorithm must change

This note examines the bound O(n (1 + log* n)²) of [closing
components](SEAL.md) from the inside. It does **not** improve the
bound. It proves four things about the method, and records the
attempts that failed.

| | statement | status |
|---|---|---|
| §2 | The bill of one price search is governed by the length c of the retained chain and by a growth parameter K: label-proportional part O(c log(en/c)) + 4.33 n/K at log₂ K extra comparisons per arrival | proved, checked |
| §3 | A constant threshold with **any** description of absolute prices in one chain is impossible: on an explicit connected matroid that is solvable exactly in O(n) comparisons, every single-chain certificate at threshold a costs Ω((n/a) log(n/a²)) comparisons, and every price menu has that many bits | proved, checked |
| §4 | The row lemma is optimal as a black box: resolving all but D claims of the true record of an arbitrary menu of entropy E on m rows needs mE/(4D) − (m/2) log₂(4em/D) expected comparisons | proved, checked |
| §5 | Hence H independent black-box levels with Θ(n)-bit menus and one shared error budget εn cost Ω(nH²/ε); with a joint bill O(n) the present accounting gives O(nH log H), not O(nH) | proved as a statement about the interface |
| §6 | Seven attempts at (a) and (b) | failed, with reasons |
| §7 | Open statements | — |

Throughout, H = 1 + log* n, logarithms are binary unless written ln,
and "proved" means a complete written proof in this note. Nothing here
is formalised in Lean.

## 1. Model and the accounting being examined

Minimum-weight basis of a matroid on n labels. The matroid is known,
all unweighted computation is free, only pairwise weight comparisons
are counted, ties are broken by public ID. The target algorithm is
Las Vegas with expected O(n) comparisons on every fixed order.

SEAL makes a **deterministic** prediction and repairs it once by
[prediction and repair](PREDICT.md). Every bound on the predictor is
worst case over orders; expectation enters only in the repair. The
predictor has H levels. At level l the current pieces have size at
most m_l, with m_{l+1} ≤ ⌈log₂ m_l⌉. In a piece of size m it runs the
[price search](PRICE_CHAIN.md) with parameter b_l against a public
menu of L price vectors. This costs O(b_l m) comparisons and leaves
at most (6m + 1 + 2 log₂ L)/b_l exceptional labels. Exceptions of all
levels add, and the sum has to stay below a fixed fraction of n.

**Lemma 1 (accounting).** Let level l process n_l labels at cost
b_l n_l and contribute at most E_l/b_l errors, for real b_l > 0, and
require Σ_l E_l/b_l ≤ εn. Then

    min Σ_l b_l n_l = (Σ_l √(n_l E_l))² / (εn),

attained at b_l proportional to √(E_l/n_l).

*Proof.* Cauchy–Schwarz gives (Σ √(n_l E_l))² = (Σ √(b_l n_l) √(E_l/b_l))²
≤ (Σ b_l n_l)(Σ E_l/b_l), with equality for the stated b_l. ∎

So with n_l = n and E_l = Θ(n) on H levels the cost is Θ(nH²/ε) for
every choice of the b_l. Linear cost needs Σ_l √(n_l E_l) = O(n).
Rounding the b_l to integers at least 1 adds at most Σ n_l, which is
already nH when every level touches every label. That is the first
point to keep in mind: **with integer b_l ≥ 1 and all labels live at
all levels, no bill, however small, brings this scheme below nH.**

## 2. What the bill of one price search really consists of

The 6n in the bill is not a property of the menu. Half of it is
hypotheses about the ranks of the retained labels, and the rest is the
factor-two mass growth per arrival. Both can be stated exactly.

Change Section 1 of the price search in one place. Let K ≥ 1 be an
integer. Sweep with the threshold total/(FK) instead of total/F, and
still multiply by F = 2^b on a miss.

**Proposition 2.** Run the first phase on n labels with this change,
and let C be the final chain, c = |C|, with final gap sizes g_0, …, g_c
(numbers of unused ranks, so Σ g_i = n − c). Let D be the number of
omitted labels whose true slot equalled the slot of their price. Then
each arrival costs at most 2⌈b + log₂ K⌉ + 2 comparisons and

    b D ≤ log₂ L + n log₂(1 + 1/K) + log₂( Cat(n) / Π_i Cat(g_i) ),

    log₂( Cat(n) / Π_i Cat(g_i) ) ≤ 3c + 1 + 1.5 (c+1) log₂((n+1)/(c+1)).

For the probe phase with depth ⌈b + log₂ K⌉ and 2^b extra copies per
surviving copy, the number R of unresolved rows of the true record
satisfies

    b R ≤ log₂ L + log₂ binom(n, c) + 2(n − c) log₂(1 + 1/K).

*Proof.* Each mark consumes more than total/(FK) of forecast mass, so
there are fewer than FK marks and a binary search over them takes
⌈log₂(FK)⌉ rounds of at most two comparisons, plus the equality test.
Every open interval between consecutive marks has forecast mass at
most total/(FK), so a miss adds at most (F − 1) total/(FK) < total/K.
A hit does not increase the total. Hence the total mass is at most
L Cat(n) (1 + 1/K)^n at the end.

Group the records by proposal and retained ranks as in Section 2 of
the price search. The group of the true proposal with the true ranks
starts inside Cat(n) unit records. Its surviving tree shapes are
exactly those whose exposed roots matched the true ranks, and the
subtrees in the final gaps are free. That is Π Cat(g_i) shapes, each
boosted D times. So F^D Π Cat(g_i) ≤ L Cat(n) (1 + 1/K)^n, which is
the first line.

For the second line use 4^g/(2 (g+1)^{3/2}) ≤ Cat(g) ≤ 4^g. The lower
bound follows from binom(2g, g) ≥ 4^g/(2√g) for g ≥ 1 and is direct
for g = 0. Then

    log₂(Cat(n)/Π Cat(g_i)) ≤ 2n − Σ_i (2g_i − 1 − 1.5 log₂(g_i + 1))
                             = 3c + 1 + 1.5 Σ_i log₂(g_i + 1),

and Σ_i (g_i + 1) = n + 1 with concavity of the logarithm gives the
claim. In the probe phase at most a fraction 2^(−b)/K of the copies
survive a row, so the number of copies grows by at most 1 + 1/K per
row, there are 2(n − c) rows, and the initial count is L binom(n, c).
A record with R unresolved rows has at least 2^(bR) copies, as in the
[row lemma](CHAIN_PROBE.md#the-row-lemma). ∎

Consequences, all immediate.

* **The rank hypotheses cost O(c log(en/c)) bits, not 3n.** The gap
  tree charges only for retained labels. A level whose chain has
  c = o(n) labels has a sublinear hypothesis bill.
* **The growth term costs comparisons, not bits.** It is 4.33 n/K
  bits for log₂ K extra comparisons per arrival in each phase.
* The total level bill is
  E_l ≤ 2 log₂ L_l + O(c_l log(en/c_l)) + 4.33 n/K_l at
  O(b_l + log K_l) comparisons per label.

**Corollary 2a (a criterion, and a correction to the target).**
Suppose the menus and chains satisfy Σ_l (log₂ L_l + c_l log(en/c_l))
= O(n) over the H levels. Take K_l = H and constant b. Then the
predictor costs O(nH log H) and makes O(n/b) errors, so the exact
algorithm costs O(n log* n · log log* n).

This accounting cannot give O(nH) from a joint bill alone. If every
level processes n labels with parameters b_l and K_l, the growth
terms contribute 4.33 n Σ_l w_l errors with w_l = 1/(K_l b_l), so
Σ_l w_l ≤ ε/4.33. The cost per label at level l is at least
b_l + log₂ K_l ≥ log₂(b_l K_l) = log₂(1/w_l), and by concavity
Σ_l log₂(1/w_l) ≥ H log₂(4.33 H/ε). So FOR_CODEX §42 should read: a
joint bill O(n) gives O(n log* n · log log* n); O(n log* n) needs, in
addition, either fewer live labels per level or a search without
per-arrival growth. Section 4 shows that the growth is not a true
lower bound for small menus, so this floor belongs to the analysis.

**The hypothesis c_l = o(n) is not met by the current retention
rule for a fixed arrival order.** *Adversary.* Take the uniform
matroid U(k, m) with k ≥ a. Its hidden partition is one closed block,
the k winners with the cheapest outsider t, and every other outsider
is a singleton priced at the rank of t. The adversary sees the public
arrival order and makes the outsiders arrive in decreasing weight.
When an outsider other than t arrives, the retained labels below it
are exactly the retained winners, and so are the retained labels at
or below its price. Its true slot is the slot of its price. So each
is either retained or counted in D, and c + D ≥ m − k − 1.
Since D is at most the bill over b, c = Θ(m). Declining to retain on
a heavy hit is no way out: omitting a label whose slot has mass
fraction 2^(−β) is paid for by a boost of at most 2^β, so an
exception would cost the adversary only β < b bits. With a random
arrival order this instance forces only O(log m) retentions in
expectation, and I have no bound in either direction for random
arrival in general. See 7.3.

[The check](explore_seal_levels_growth.py) reruns the first phase on
the three menus of check_price_chain.py with b ∈ {1, 2} and
K ∈ {1, 2, 4, 16}, 1,440 searches. It asserts the growth bound after
every arrival in exact integer arithmetic, the mass F^D Π Cat(g_i) of
the true group, and both displayed inequalities. The largest observed
ratio of the gap bill to its bound is 0.54.

## 3. One chain of absolute prices cannot work at a constant threshold

This answers option (b) in the negative for every description of the
prices: interval freedom, relative coding and partial orders included.
What fails is not the coding. A single sorted chain that certifies the
crossing exchanges contains the answer to a sorting problem that the
optimisation problem does not ask.

**The matroid.** Fix k ≥ 2 and N ≥ 2. Let D be the direct sum of N
copies g_1, …, g_N of the uniform matroid U(k, 2k), the **gadgets**,
and let M(N, k) be the free extension of D by one label e. Its
independent sets are the independent sets of D, and J + e for J
independent in D with |J| < Nk. It has n = 2kN + 1 labels and is
connected, because B + e is a circuit for every basis B of D.

M(N, k) is easy. Select the k cheapest labels of each gadget with a
linear selection algorithm. They form the optimum B of D. The
fundamental circuit of e is B + e, so e replaces the dearest label of
B if it is cheaper. This is exact and costs O(n) comparisons.

**The orders.** For a permutation π of the gadgets let σ_π place
gadget g at the ranks (π(g) − 1)·2k + 1, …, π(g)·2k, in ID order
inside, and e last. Call these ranks the **run** of g.

**Plans.** As in SEAL §4, a plan at threshold a is a basis A, a
partition into blocks and a set Z. A block U is either terminal, with
|U| ≤ a, or has a marked y in U − A such that all components of
M_A(U) − y have size at most a. We use only these size tests. The
block order test and the bound on the number of triggers restrict
plans further. An exchange of A is a pair (b, y) with b in A, y
outside, A − b + y a basis. It is crossing if its ends lie in
different blocks, and uncovered if neither end is in Z.

**Lemma 3.1 (exchange graphs).** Let A be a basis of M(N, k). If e is
not in A, every gadget g has |A ∩ g| = k and the exchanges of A inside
g form the complete bipartite graph between A ∩ g and g − A. If e is
in A, the same holds for all gadgets but one.

*Proof.* If e ∉ A then A is a basis of D. In U(k, 2k) every k + 1
labels form a circuit, so y in g − A is exchangeable with every label
of A ∩ g. If e ∈ A then A − e is independent in D of size Nk − 1, so
exactly one gadget g_0 has |A ∩ g_0| = k − 1. For another gadget g and
y in g − A, the set (A ∩ g) + y is a circuit of D, hence of M. ∎

**Lemma 3.2 (a gadget cannot be defused cheaply).** Let 1 ≤ a ≤ k.
In any plan at threshold a, let g be a gadget with |A ∩ g| = k. If no
uncovered crossing exchange has both ends in g, then |Z ∩ g| ≥ k − 1.

*Proof.* Let W and O be the labels of A ∩ g and of g − A outside Z.
Every pair in W × O is an exchange, so all of them lie inside blocks.
If W or O is empty, |Z ∩ g| ≥ k. Otherwise W ∪ O is connected by
these exchanges, so it lies in one block U. U is not terminal unless
|W| + |O| ≤ a. If U has the marked label y, the components of
M_A(U) − y are those of the induced exchange graph by SEAL §1. If O
contains a label other than y, then (W ∪ O) − y is connected, so
|W| + |O| − 1 ≤ a. Otherwise O = {y}. In the three cases |Z ∩ g| is
at least 2k − a, 2k − a − 1 and k − 1, and a ≤ k. ∎

So with |Z| ≤ z all gadgets except at most z/(k − 1) + 1 contain an
uncovered crossing exchange. Call these gadgets **pinned** and put
N′ = N − ⌊z/(k − 1)⌋ − 1. For k ≥ 3 and z ≤ εn this is at least
(1 − 3ε)N − 2.

**Definition.** A **single-chain certificate** for an order consists
of a comparison transcript P, a set C of labels totally ordered by P,
and a plan such that for every uncovered crossing exchange (b, y)
there are c < c′ in C with b ≤ c and c′ ≤ y known from P, allowing
b = c and c′ = y.

This is what the price search delivers for the true record: c is
chain member j(b) and c′ is member j(y) + 1 in Section 3 of
PRICE_CHAIN.md, and the hidden partition of SEAL §1 is a plan.

**Theorem 3.3.** Let 1 ≤ a ≤ k, k ≥ 2. Any deterministic algorithm
that produces, on every order σ_π, a single-chain certificate at
threshold a with |Z| ≤ z makes at least log₂(N′!) comparisons on
average over π. A randomised algorithm that does so with probability
at least 1/2 on every order makes at least ½ log₂(N′!) − 1 expected
comparisons on some order.

*Proof.* Let (b, y) be an uncovered crossing exchange inside a pinned
gadget g and c < c′ its chain members. Their ranks lie between those
of b and y, hence in the run of g, so c and c′ belong to g. Thus C
contains two labels of every pinned gadget.

At a leaf of the comparison tree the algorithm has fixed C and P has
sorted it. Let S be the set of gadgets with at least two labels in C.
The leaf determines S and, through the order of C, the relative order
of the runs of S. S contains all pinned gadgets, so |S| ≥ N′. At most
N!/|S|! ≤ N!/N′! permutations π are consistent with this. Hence under
uniform π every leaf has probability at most 1/N′!, the leaf has
entropy at least log₂(N′!), and so has the expected depth. For the
randomised statement condition on success: H(π) ≤ H(leaf) + 1 +
½ log₂(N!/N′!) + ½ log₂ N!. ∎

**Corollary 3.4 (menus).** Let a menu of price vectors have the
property that for every σ_π some vector p, with some plan at threshold
a ≤ k and some Z with |Z| ≤ z, satisfies r(b) ≤ p(b) ≤ p(y) < r(y) on
all uncovered crossing exchanges. Then

    L ≥ N′! / (2k)^{N′},   log₂ L ≥ N′ log₂(N′/(2ek)).

*Proof.* For a pinned gadget g with run index i, the price p(b) of the
winner of an uncovered crossing exchange inside g lies in
[r(b), r(y) − 1], so ⌈p(b)/2k⌉ = i. Fix p. A served π agrees with one
of the at most 2k values ⌈p(x)/2k⌉, x in g, on all gadgets outside a
set of N − N′ gadgets. There are at most binom(N, N′) (2k)^{N′}
(N − N′)! such π. ∎

The bound counts price vectors. It does not depend on how they are
written down. This is the sense in which no coding of block prices
helps.

**Corollary 3.5 (thresholds and levels).** Take k = a ≥ 3 and
z = εn with ε < 1/6. A single-chain level at threshold a on a piece of
m labels of this kind costs at least

    ((1 − 3ε) m/(2a) − 3) · log₂( (1 − 3ε) m/(4e a²) − 1 )

comparisons, and its menu has at least that many bits. For this to be
at most γm with a = m^{o(1)}, a must be at least
(1 − 3ε − o(1)) log₂(m)/(2γ). In particular:

* a constant threshold costs Θ((m/a) log m), which matches the cost
  of sending the block permutation;
* at a = ⌈log₂ m⌉ the menu needs (½ − o(1))(1 − 3ε) m bits, so the
  permutation term of SEAL §2 is tight up to the factor two;
* a rule m ↦ a(m) for thresholds that guarantees single-chain levels
  of cost at most γm on **every** piece of m labels has
  a(m) ≥ (1 − 3ε − o(1)) log₂(m)/(2γ), because M(N, a(m)) may be the
  piece. The recursion m ↦ a(m) then has depth at least
  log* n − O(log* γ) on inputs whose pieces are as large as the rule
  allows. I did not construct such inputs; see "not proved" below.

Since the trigger loss n/(a+1) must itself be below εn, a real scheme
has a ≥ 1/ε. That is why the gadgets have 2a labels and are hard to
defuse: with gadgets of a + 2 labels a single exceptional label per
gadget would be affordable and the argument would be empty.

**What the adversary and the algorithm can each do.**

* The algorithm may use any basis A, including ones containing e, and
  any blocks, connected or not. Lemma 3.2 covers this. The exception
  for one gadget when e is in A is real; the check finds it.
* The algorithm may cover edges by Z. Each gadget costs k − 1 labels.
* The algorithm may code prices in any way. Corollary 3.4 does not
  care.
* What the lemma does **not** exclude: several chains. Here one chain
  per gadget, each also containing e, certifies everything with local
  ranks and no information about π. The gadgets are public in this
  example because D is a direct sum once e is deleted. So the theorem
  is a barrier for one chain of absolute ranks per piece, which is the
  design of SEAL, and not for a multi-chain design. It is not a lower
  bound for the problem, which is linear on M(N, k).
* Not proved: one matroid that forces the bound at all levels of a
  recursion at once. Pieces of a gadget are uniform minors and are
  easy. A nested family would need gadgets that are robust at one
  scale and contain robust gadgets at the next.

[The check](explore_seal_levels_cover.py) enumerates **all** bases
and **all** partitions passing the size tests, the acyclicity of the
block order and the trigger count, on free extensions of N gadgets:
N = 2 with U(2,4) at a = 1, 2 (222,108 and 593,100 plans), and, as a
test of the same splitting argument on a gadget outside the family,
U(1,3) with N = 2 and N = 3 at a = 1 (6,207 and 1,864,971 plans). In
every plan every gadget with a full share of A contains a crossing
exchange, and for U(2,4) the fewest labels covering them number at
least min(k − 1, 2k − a − 1) = 1. With U(1,3) the one gadget hit by e
in A is unsplit in 2,220 and 778,113 plans, so that exception cannot
be dropped. At a = 2 with U(1,3), outside the hypothesis, 3,915 of
9,378 plans leave a gadget whole, so the test can fail. For U(2,4),
U(3,6) and U(4,8) the script also checks Lemma 3.2 on all ways blocks
can meet one gadget, for all a ≤ k; the bound k − 1 is attained every
time. The enumeration of whole plans was not run for k ≥ 3, so for
those the cover bound is checked only gadget by gadget.

## 4. The row lemma is optimal as a black box

The second ingredient of the price search is the
[row lemma](CHAIN_PROBE.md#the-row-lemma): with bm comparisons every
record has at most (m + log₂ L)/b unresolved rows. So T·D ≤ m(m + E)
with T comparisons, D exceptions and E = log₂ L. The next theorem says
that for arbitrary menus this trade-off is right up to the factor
four, even for randomised algorithms, even in expectation, and even
if only the true record matters.

**The row game.** There are m targets x_1, …, x_m and a common sorted
list c_1 < … < c_q, q = 2^λ. Target x_t falls into gap g_t, uniform in
{0, …, q − 1} and independent, meaning c_{g_t} < x_t < c_{g_t + 1}
with c_0 = −∞. Targets in one gap are ordered by index. A uniformly
random set S of m_0 rows, independent of the gaps, is **active**. The
true record claims x_t < c_{g_t + 1} on active rows and is blank on
the others. The public menu consists of all records obtained from
some S and some values, so

    log₂ L = log₂ binom(m, m_0) + m_0 λ ≤ m_0 (λ + log₂(em/m_0)).

Every claim of the true record is true. A row is resolved when the
transcript implies its claim. The algorithm may compare any two
labels, targets included.

**Theorem 4.1.** For every randomised algorithm, with T its number of
comparisons and D the number of unresolved rows of the true record,

    E[D] ≥ m_0 (1 − (E[T] + m)/(mλ)).

*Proof.* Fix a deterministic comparison tree. Its leaf depends on the
gaps only. For a leaf ℓ let u_t(ℓ) be the least j such that the
transcript at ℓ implies x_t < c_j. Let Y count the rows with
u_t = g_t + 1; these are the rows on which the tight claim is
resolved, active or not. Let d be the depth of the leaf reached. Then

    E[2^{λY − d}] ≤ Σ_ℓ 2^{−d(ℓ)} Σ_g q^{−m} 2^{λ·#{t : g_t + 1 = u_t(ℓ)}}
                  = Σ_ℓ 2^{−d(ℓ)} Π_t (1 + (q − 1) Pr[g_t + 1 = u_t(ℓ)])
                  ≤ (2 − 1/q)^m,

where the inner sum was extended from the inputs reaching ℓ to all
inputs, each event has probability at most 1/q, and Σ_ℓ 2^{−d(ℓ)} ≤ 1.
By Jensen λ E[Y] − E[T] ≤ m log₂(2 − 1/q) < m. This is linear in the
strategy, so it holds for randomised algorithms. S is independent of
the transcript, so E[D] = (m_0/m) E[m − Y]. ∎

**Corollary 4.2.** Let 2D ≤ m and let λ = ⌊E/(2D) − log₂(em/(2D))⌋ ≥ 1.
There is a menu with log₂ L ≤ E on m rows such that every algorithm
with expected fewer than D unresolved rows of the true record makes
more than

    m λ/2 − m ≥ mE/(4D) − (m/2) log₂(4em/D)

expected comparisons on some input.

*Proof.* Take m_0 = 2D. Then E[D] < D forces (E[T] + m)/(mλ) > ½. ∎

Remarks.

* For menus with E ≥ m and D ≤ m/64 this matches the row lemma up to
  a constant: T·D = Θ(mE). The logarithmic term is then at most half
  of the main term.
* For small menus the term m in the row lemma is **not** forced. A
  binary search among the at most L forecast positions of a row
  resolves every record, so m⌈log₂(L + 1)⌉ comparisons give D = 0.
  The per-row growth is a cost of the analysis.
* The hard menus are abstract. I did not find a matroid whose price
  menus contain them. In a matroid an algorithm may compare the two
  ends of an exchange directly, which no row does. This is the same
  caveat as in [the matching barrier](MATCHING_ADVICE.md), which
  already has the shape Ω(n log* n) for a shared preparation.

[The check](explore_seal_levels_rows.py) computes, by dynamic
programming over all knowledge states, the exact maximum over **all**
adaptive strategies of E[λY − T] and of E[2^{λY − T}], for
(m, q) = (1,4), (1,16), (1,64), (2,4), (2,8), (2,16), (3,4). The
second maximum equals (2 − 1/q)^m in every case, so the inequality in
the proof is tight. The first is at most 1.5 against the bound
m log₂(2 − 1/q).

## 5. The barrier, stated once

**Theorem 5.1 (interface barrier).** Consider H row games on disjoint
label sets in disjoint weight ranges. Each is the game of Section 4
with m = n rows, m_0 = 2εn/H active rows and menu entropy at most cn.
An algorithm that keeps the total expected number of unresolved rows
of the true records at or below εn makes at least

    (nH/2) · ( cH/(2ε) − log₂(4eH/ε) )

expected comparisons on some input.

*Proof.* The menus have λ = ⌊cH/(2ε) − log₂(eH/(2ε))⌋. Comparisons
between different games are answered by the weight ranges, so
Theorem 4.1 applies to each game with the comparisons T_l inside it.
Summing, Σ_l E[D_l] ≥ m_0 (H − (Σ_l E[T_l] + nH)/(nλ)). If the left
side is at most εn = m_0 H/2, then Σ_l E[T_l] ≥ H(nλ/2 − n). ∎

The menus are fixed before the algorithm chooses how to spread its
errors over the levels, so no allocation helps.

Read together with Lemma 1, Theorem 3.3 and Proposition 2 this says
where the square lives and what a linear algorithm has to do
differently. A scheme of the present type has these features:

1. one sorted chain of absolute ranks per piece;
2. a search that uses nothing about a level's menu except its size;
3. menus of Θ(n) bits at each level, found independently;
4. every label live, and compared at least once, at every level;
5. errors added over the levels, one repair at the end.

Given 2 to 5 the cost is Θ(nH²), and this is optimal for the
interface: Lemma 1 gives the upper side and Theorem 5.1 the lower.
Given 1, a rule with linear cost per level has thresholds of order
log m, hence about log* n levels, and no description of prices changes
that (Theorem 3.3, Corollary 3.5 with its caveat). Hence:

* **to reach O(n)** the scheme must give up 1 or 4. Either some
  certificate other than one chain per piece allows O(1) levels, or
  the number of live labels decays geometrically. Giving up 3 alone
  yields at best O(n log* n · log log* n) in the present accounting,
  and never less than n log* n because of 4;
* **to reach O(n log* n)** it suffices to make the joint bill O(n)
  and to remove the per-arrival growth, and it is necessary to give
  up 2 or 3.

What is not proved: that 3 is forced. Corollary 3.5 shows that the
menu of a single-chain level at a = ⌈log₂ m⌉ needs about m/2 bits on
gadget pieces. That is one level. The other Θ(n) terms are the rank
hypotheses and the growth of Section 2, which belong to the analysis.

## 6. Attempts that failed

**6.1 Joint records over all levels.** The true hierarchy built from
the true optimum G is one object. G is common to all levels, the
level forests nest, and the trigger masks decay. One would like a
single menu of hierarchies. *Why it fails.* The level l + 1 witness
that SEAL needs is the closing process on the pieces of the plan
**chosen** in §4, which is not the true plan and whose basis A need
not be G. That witness is not part of any level l record. Menus for
different levels are therefore separate and each pays its own
description of a greedy basis of the chosen pieces. A joint search
would need chains per piece while the pieces still depend on the
record.

**6.2 One global chain, local prices.** A record knows its own
pieces. It could forecast, in a single global chain, the two members
of its own piece around the local price. No interleaving of pieces
would be described, only the positions of the s thresholds of a piece
among the retained labels of that piece, about s log₂(e(c + s)/s)
bits. *Why it fails.* The forecast is then a range of slots of the
global chain, not a slot. The spill marks bound the mass of point
forecasts per interval. Ranges of different records overlap without
order, a located interval can meet most of the mass, and the boost is
no longer paid for. Inserting a label at its exact global slot costs
log₂ |C| comparisons instead of b. Testing the heavy ranges one by
one costs 2^b comparisons, not b, because pairs from different
sub-chains are not linearly ordered. A test of one pair says nothing
about records with other pairs, so there is no halving.

**6.3 Ordinal prices instead of rank hypotheses.** A record needs
only the slot of each threshold in the chain. *Why it fails as a
saving.* The hypothesis has to be extended online, at every insertion
into a gap that contains a threshold. Learning a threshold among
adaptively inserted points has unbounded mistake count: against any
online split of the mass, the true record's share can be made to
halve at every such insertion. That is one bit per
retained label, the same order as the gap tree by Proposition 2. The
gap tree is the prior that makes these splits proportional to the
number of ranks on each side.

**6.4 Anchoring prices at trigger labels and sorting the triggers
first.** If every trigger were in the chain, each price would be
glued to a chain member and no rank hypothesis would be needed.
Sorting s ≤ m/(a + 1) triggers costs at most m comparisons when
a ≥ log₂ m. *Why it fails.* The trigger set depends on the record.
Inserting the anchor of every heavy group of records costs
F log₂ m per arrival, and there is no bound on the number of false
anchors.

**6.5 Relative prices and interval freedom, in one chain.** On
disjoint chains of blocks with multi-scale gaps, coding each price
relative to its predecessor costs O(1) bits per block when gap
lengths vary smoothly. *Why it fails.* Corollary 3.4 counts price
vectors, however coded. Two adjacent runs of one chain pin a price to
a run, and the runs of different chains interleave freely.

**6.6 Nested level forests in O(n) bits.** Coding, inside each
piece, which tree edges are cut costs log₂ binom(m, c) for c cuts,
and Σ over all pieces of c = O(n). *Why it does not reach O(n).* The
sum Σ_l C_l log₂(en/C_l) over levels with Σ C_l ≤ n is n log₂(eH)
when every level cuts n/H edges, for instance when a fraction 1/H of
the remaining labels become singletons at each level. The level at
which a label leaves is log₂ H bits of information about a laminar
family. So O(n log H) stands; I have no matroid realising it.

**6.7 Other recursions.** Solving the pieces exactly and repairing
at every level gives T(n) = 32 (O(n) + Σ T(pieces)), that is
32^{log* n} per label. Stopping after j levels and sorting pieces of
size m_j costs n(j² + log m_j), minimised near j = log* n. Choosing
among plans by a sorted sample needs ln L = O(n/log² n) by
[the shared sample bound](IMPROVING_CUTS.md#choosing-among-many-decompositions),
far below the 7n bits of the menu. Thresholds of smaller order than
log₂ m are excluded by Corollary 3.5. Larger ones, such as
a = log² m, make the permutation cost m/log m bits but leave the
number of levels unchanged up to a constant factor.

## 7. Open statements, sharpest first

**7.1 Multi-chain certificates.** Theorem 3.3 leaves exactly one way
to a constant threshold. Is there a constant a and, for every
matroid, a **public** family of label sets E_1, …, E_r with
Σ |E_i| = O(n), such that for every order the hidden partition at
threshold a has every crossing exchange inside some E_i, and the
local ranks of the triggers within the E_i are described by O(n) bits
in total? On M(N, k) the sets g_i + e work. If yes, one price search
with a chain per E_i, arrivals (x, i) for x in E_i and joint records
should certify all crossing edges in O(bn) comparisons with O(n/b)
exceptions, and pieces of constant size are sorted: expected O(n).
This implication is a sketch, confidence about 75%; the bills of the
chains add to O(Σ |E_i|) by Proposition 2, and I did not write out
the probe phase. If the sets may depend on the record this
is attempt 6.2. A negative answer would need a matroid whose blocks at
threshold a are grouped differently by different orders, with
(n/a) log n bits of grouping.

**7.2 Do price menus contain the hard row menus?** Find a matroid
whose price menus force T·D = Ω(mE) in the probe phase, or show that
the comparison of the two ends of an exchange, or the rank function,
always gives T·D = o(mE). The uniform matroid is an example of the
second kind: comparing every label with one sampled pivot gives εm
expected errors at m + o(m) comparisons for every fixed ε, where the
price search spends Θ(m/ε).

**7.3 Short chains.** Is there a retention rule under which the chain
of a level has o(n/H) labels on the true record's account, without
making exceptions cheap? By Proposition 2 this removes the rank
hypotheses from the bill.

**7.4 All levels at once.** Is there one matroid on which every
level of a single-chain recursion pays the bound of Corollary 3.5?

## Checks

    nice uv run python explore_seal_levels_growth.py    # Section 2
    nice uv run python explore_seal_levels_cover.py     # Section 3, a few minutes
    nice uv run python explore_seal_levels_rows.py      # Section 4

All three end with a line stating success. They import
check_price_chain.py, check_batch_repair.py and check_boundary.py
unchanged.
