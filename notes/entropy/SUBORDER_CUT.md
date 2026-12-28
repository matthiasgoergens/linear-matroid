# Exact optimisation from the information shared by two suborders

[Sparse views](VIEW_REPLAY.md) allows two small samples that leave
most labels uncovered, with a separation from full cuts.

[Pairwise separation](ARROW_CUT.md) gives expected O(h(n+J))
comparisons when a hidden cut separates every uncompared pair with
probability at least 1/h on each order. J measures the information
shared by the two suborders given the cut. The cut can depend on the
order. The proof uses prediction with actual exchange partners and
one information budget for the entire repair tree.

Take **any** distribution on the strict order Π of the n labels of
any matroid. Colour each label red or blue independently and fairly.
Write A and B for the colour classes. Define

    J = E_cut I(Π restricted to A ; Π restricted to B).

Compute the mutual information in bits for each fixed cut, then
average. The suborders do not say how the colours interleave.

**Theorem (written proof).** A deterministic comparison tree correct
on every input has expected cost O(n + J). More generally, colour
whole blocks of any known partition of maximum block size b, using
independent fair coins per block. The bound is O_b(n + J).

The tree can depend on the prior and the partition. The colouring is
for analysis only. The algorithm uses neither numeric keys nor a
reference distribution. Structural computation can be expensive.

For any auxiliary variable Z,

    J ≤ I(Z ; Π) + E_cut I(Π_A ; Π_B | Z).

Indeed adjoin Z to one side. Independent block keys conditional on Z
make the last term zero. More generally a product of independent block
laws induces independent suborders across this cut. Divergence to it
bounds the conditional cut information by data processing and the
divergence decomposition for products. This recovers the
[hidden block bound](BLOCK_ANCHORS.md) without fitting those models.

For a uniform order J = 0. For two fixed lists of m labels each
appearing in the same uniform permutation, concatenate the first
permuted list and then the second. Use blocks pairing the
copies. Again J = 0. With individual colours J can be Θ(n log n)
in this example, since a linear number of pairs are split and their
relative order is visible on both sides. Thus the theorem by itself
does not establish linear comparisons in the worst case.

## 1. Searches and certificates

Use the [block interval certificates](BLOCK_ANCHORS.md#1-certify-by-moving-a-block-together).
Compare within each original block once. At each stage work in the
active minor with s remaining labels in r nonempty blocks. Start a
fresh empty chain of actual anchor labels. Use integer scale m ≥ 4,
d = 2^(−m) and k = d^(−4).

At a public history, for each nonanchor i compute its **actual
posterior probabilities** of lying in each open gap of the chain,
including exterior gaps. Make every gap of probability greater than
d a heavy singleton. Within each light run combine consecutive gaps
until reaching mass d or the end of the run. There are at most 4/d
groups and each light report has probability at most 2d. Use binary
search in O(m) comparisons. A group denotes the open bracket between
its outer anchors or sentinels. On null histories use any distribution
for the design. The comparison certificates still hold.

At every step stop with probability 1/(r+1). Otherwise sample a
uniform active block and ask **all** its searches at once using the
current design. This is one pilot report. Anchors return a constant.
With probability d insert one uniformly chosen heavy hit in that
block, if any, in its known slot. All coins and reports are public.
Update the posterior and repeat. At the stop freeze the current
design and obtain one report vector X_i per active **block** i.
Write X for this batch. No redesign occurs within the batch.

Promote all heavy hits in a gap if it contains at most 4k of them.
Sort these promotions in that gap. Other hits retain open brackets.
Points are the anchors and promotions. Discard point status between
stages. Use only the reported groups, sorted lists and public
decisions for posterior updates. Internal comparison traces need
not be recorded.

For clarity, in each active block tighten the lower endpoint of a
nonpoint to the largest earlier lower bound including its own, and
the upper endpoint to the smallest later upper bound including its
own. Place formal slots just inside these boundaries, using the
known block order for ties. A point has its true position twice.
Write L,R for the two completions, l_x,r_x for x's slots. They
respect the internal orders. With the earlier members of x's block
fixed as predecessors, write f_x(U,t) for its greedy bit at t with
outside keys placed according to U.

The guaranteed lower and upper bits are f_x(L,r_x), f_x(R,l_x)
by predecessor inclusion. Fix equalities by contraction and deletion.
The number still active equals the sum of the two charges per label

    f_x(L,l_x) − f_x(L,r_x),     f_x(R,l_x) − f_x(R,r_x).

The two completion ranks cancel. Each charge is zero or one and
points pay zero. Let c denote the number of charges on light hits.

## 2. The stopping identity and crowded hits

For any nonnegative costs a_i at the current history, one per block,

    E_stop Σ_i a_i = E Σ_pilots a_sampled.                     (1)

Indeed conditional on reaching a history, stopping and sampling
each particular block have identical probabilities. Sum over all
histories. The expected number of pilots is r.

If a gap contains h > 4k heavy hits, at least h/2 have k hits on
either side. Sampling a block containing such a middle hit gives
that hit insertion probability at least d/b. The insertion splits
a gap leaving at least k active labels on each side. There are at
most s/k such insertions in the stage by the
[gap budget](../../LinearMatroid/AnchorInformation.lean). Apply (1) to
the number of middle hits in a block. Expected crowded hits are at
most 2bs/(dk) = 2bsd³. Thus expected survivors are at most

    E c + 4bsd³.                                               (2)

Throughout a stage these bounds can be conditioned on stage entry.

## 3. Light charges force redundant reports

Fix a stopping history and define the total correlation

    T(X) = Σ_i H(X_i) − H(X) = D(law(X) || ∏_i law(X_i)).

We claim, with C_b = 4b(2b+1),

    (m−1) E[c | history] / C_b ≤ T(X) + O_b(s).                (3)

**Single labels.** First consider b=1. Choose the orientation with
more light charges. Record it, its completion basis and the set of
charged light labels in that orientation. For L they all win at L
and lose upon moving to their right endpoints. Their thresholds
are the earliest exchangeable outsiders. All outsiders' reports
are available if we hide just the chosen labels. The reverse R
case uses the latest exchangeable winner.

We only need the **category** of the threshold, meaning an anchor
or one of the elementary open gaps. Completion slots in a given
gap have that gap's category. The earliest category in a set can
be found without knowing the internal order of promoted points.
Each threshold forces one possible search group for its hidden label
since it separates the two slots strictly inside that bracket.
An anchor at the edge of a bracket cannot separate those slots.

**Blocks.** Choose one light charge per contributing block and
retain the heavier orientation by count. This keeps at least c/(4b)
charges. In that completion, each chosen block C has an outside
interface J_C of at most b labels, the difference between greedy
outside C with C deleted or contracted. Draw arcs from C to the
other chosen blocks meeting J_C. Outdegree at most b gives a
(2b+1)-colouring by reverse degeneracy order. Keep a largest colour.
Send the orientation, completion basis, retained targets and a
crowded flag per gap, all in O_b(s) bits.

Hide the report vectors of the retained blocks. The outside decoder
in [the block proof](BLOCK_ANCHORS.md#2-an-interface-of-at-most-b-outside-labels)
applies. For a target x in C, contract its earlier block members,
delete the rest of C, and find the first outside prefix spanning x.
The other hidden blocks miss J_C, so fix their statuses to the
completion basis by contracting winners and deleting losers. This
preserves the threshold because the two scans with and without x
contracted agree with the completion on those blocks. Their one
differing label is the threshold.

Again only the category is needed. In every visible block, the
category of each tightened slot follows from its reports, the crowd
flags and the internal block order. Taking a prefix through a whole
category requires no internal sorting. Test span after each such
prefix to recover the threshold category. This forces one original
light group for x. It need not determine the reports of its blockmates.

**Probability calculation.** The message M may depend on extra
comparisons beyond X. Use its true conditional kernel given X also
under the product of the report marginals. On report vectors of
zero joint probability send a distinct dummy message with zero
targets. This defines the kernel everywhere and preserves the true
message law. For a fixed nondummy message
with u retained targets, expose all visible blocks' reports. Each
hidden block must hit a specified event of marginal probability
at most 2d. They are independent under the product, so the product
probability of the message is at most (2d)^u. This is a necessary
condition and does not condition the product on the message.
Data processing to M gives T(X) ≥ (m−1) E u − H(M), proving (3).

## 4. Two kinds of information pay for redundancy

For a fixed report law colour the r blocks independently. Write
opp(i) for the side opposite i. Then

    T(X) ≤ E_cut [ I(X_A ; X_B) + Σ_i I(X_i ; X_opp(i)) ].     (4)

Indeed H(X_A) ≥ Σ_{i in A} H(X_i | X_{A minus i}) by the chain
rule. On averaging, flipping just the colour of i converts the
right side into E Σ_{i in B} H(X_i | X_A). Add the other direction
and rearrange. [Lean](../../LinearMatroid/SuborderCut.lean) checks the
corresponding submodular inequality on rational tables.

The batch itself will pay for the first term. The pilots pay for
the second, which can count one shared bit many times. This is why
the algorithm recomputes the posterior between pilots.

## 5. The potential across a fixed cut

Fix the colours of all original blocks for the entire algorithm.
They never enter the design. At a public history give each side
its original suborder and the list of ranks of the current anchors
among that side's active labels, using counts of strictly smaller
keys. Denote these augmented variables by U,V. The potential is their
mutual information conditional on public history. All changes below
are in conditional expectation. It starts at I(Π_A ; Π_B).

Each block report is a function of its own side's augmented data.
The identity of every anchor is public. Given the side's suborder,
the anchor counts suffice to compare each of its active keys with
all anchors, even anchors on the opposite side.

* A pilot from side A discloses X_i, a function of U. The drop before
  updating the anchor list is exactly I(X_i ; V), hence at least
  I(X_i ; X_B) for the hypothetical batch at that history. The
  analogous fact holds on B. Coins alone spend no information.
* At the stop the two vectors X_A,X_B are local functions of U,V.
  Revealing both drops the potential by at least I(X_A ; X_B), by
  expanding I((X_A,U) ; (X_B,V)) with the chain rule.
* Sorting the promoted lists can increase the potential by at most
  s bits. Reveal first the two within-side orders, which are local
  functions, then the word of side names in each merged order. The
  words have total length at most s. This is an analysis of the same
  public sorted lists for each cut. Initial within-block sorting is
  local too. Forgetting the anchor ranks at stage end cannot increase
  the potential.

**Inserting an anchor.** Each side appends one rank in a known
position of its nondecreasing list. The possible increase is bounded
by the sum of the two conditional entropies of the new ranks given
their respective old lists and public data. With sentinels 0 and s,
an insertion splits a span a+b into a,b. Encode the smaller span
and its side. As in the [insertion estimate](ANCHOR_INFORMATION.md#4-learning-hidden-anchor-positions),
the length O(1+log₂(1+min(a,b))) is covered by a constant plus a
constant times the increase of Σ log₂(1+span). For u insertions the
total length per side is O(u + u log₂(1+s/u)), zero at u=0.
Since E u ≤ dr ≤ ds, Jensen gives O(ds(1+m)) = O(s) in expectation.

Apply (1) with a_i = I(X_i ; X_opp(i)) at each pilot history.
Thus both terms in (4), averaged over stops and cuts, are paid by
potential drops. The active blocks retain independent fair colours
because the entire transcript is generated without using the cut.
Telescoping over the algorithm and averaging yields

    Σ_stages E T(X) ≤ J + O(E Σ_stages s).                    (5)

For the unbounded pilot loop one may first telescope through a
finite truncation. Potentials are nonnegative and the nonnegative
charges and insertion costs pass to the limit by monotone convergence.

## 6. Finish

Use scales m_j = 2^(j−1) m_1. Sort the remaining labels before
the first stage with m_j ≥ log₂ n. With A = Σ_j m_j s_j, (2),
(3) and (5) imply

    E Σ_j m_j c_j ≤ O_b(J + E Σ_j s_j),
    E A ≤ m_1 n + O_b(J + E Σ_j s_j).

Here m d³ is bounded, and each next scale is twice the current one.
All constants are independent of m_1. Take m_1 sufficiently large
depending only on b and absorb E Σ s_j ≤ E A / m_1. The final sort
is covered by the same estimate. Each stage costs O_b(ms) in
expectation, including O(m) per sorted promotion and the pilots.
Every terminating tape gives sound certificates on every order.
There are finitely many orders and almost sure termination on each,
so fix a tape terminating everywhere with at most the prior mean cost.

[Finite checks](../../scripts/check_suborder_cut.py) test the entropy inequality
by integer counting and verify single-label message uniqueness on
two small binary matroids, including ambiguous promotion orders.
The Lean results are local algebra and rank lemmas. The probabilistic
argument and full comparison-tree theorem are written proofs. The
general worst-input question is still open.
