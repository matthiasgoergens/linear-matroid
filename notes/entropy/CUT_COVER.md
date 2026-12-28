# Two passes cover a whole exchange graph across a hidden cut

[Replay from a sample](PROBE_REPLAY.md) replaces the second pass
by a deterministic skip count argument and localises the first
to actual adaptive probe answers on any hypothetical hard sequence.

[Arrow cuts](ARROW_CUT.md) charge one exchange per loser. We can
charge **all** exchanges that cross the cut, with one payment per
exceptional vertex. This allows a hidden, order-dependent set of
pairs that the cut never separates. The algorithm need not identify
those pairs. It searches for a basis with a sparse graph of
uncertified exchanges and runs [nominations](../certificates/NOMINATION.md).

## Theorem

Fix a law of the strict weight order Π of any n-element matroid.
Let C be any hidden random red/blue colouring, possibly dependent
on Π. Write A,B for the sides and

    J = I(Π_A ; Π_B | C)

for the conditional mutual information in bits between the induced
orders. For each supported order π draw the graph D(π) of pairs
separated with conditional probability **less** than 1/h given π,
where h ≥ 1. Suppose every induced subgraph on s labels has at
least 3s/4 vertices of degree at most d, for a fixed integer d.
For example bounded arboricity suffices, by the degree sum.

Then there is a deterministic comparison tree correct on every
order with expected cost

    O_d(h (n + J)).

The tree may use the prior. It sees neither C nor D. There is no
entropy charge for describing D. Only weight comparisons count.
A second bound below allows hidden groups of growing size.

**Hidden groups.** Given Π and any latent variable Z, suppose Z
specifies a partition into groups of size at most b. Colour whole
groups independently and fairly. When different Z can give different
groups for the same order, take h = 4. Each vertex has at most
2(b−1) neighbours in D(π), since each such neighbour has conditional
probability greater than 1/2 of being a group mate. Moreover

    J ≤ H(Z) + I(Π_A ; Π_B | C,Z).

Thus for fixed b we get linear cost whenever the right hand side is
O(n). This includes exponentially many possible partitions into
independent random vectors of keys with arbitrary dependencies inside
each vector. It removes the common known partition requirement in
[block anchors](BLOCK_ANCHORS.md) in this regime. In fact for
these independent vectors one can replace H(Z) by I(Π ; Z):
conditional on Z, C is independent of Π, so use
I(Π_A ; Z | C) ≤ I(Π ; Z | C) ≤ I(Π ; Z).
The conditional suborder term can also be bounded by mean conditional
divergence to independent group models, by data processing.

## 1. What the comparisons certify

Consider a call on s labels. Use the current orientation of
the call, reversing priorities whenever the matroid is dualised. Let G be the actual optimum
and write y → x for a feasible exchange at G, winner to loser.
Thus y precedes x. All references to G and colours in the probes
are private to the analysis.

Use the [pilot procedure](ARROW_CUT.md#2-a-single-prediction)
twice, with the same public orientation. Start with an empty chain.
Each pass ends with points on a chain and open brackets for the
remaining labels. Keep the entire first chain, including promoted
points, as the starting chain for pass two. Read all labels again
except points. No intersection of old and new brackets is required.

Let L(x) be the first lower endpoint and U(y) the second upper
endpoint, using the point itself for a point. Use exterior sentinels.
The final chain orders all finite endpoints. Whenever U(y) ≤ L(x)
the transcript certifies y cheaper than x for distinct labels.
In the public graph for **any** candidate basis keep just its
exchanges failing this test. One can also remove other comparisons
known in the right direction.

Here is the cover for the true G. Consider only **opposite-colour**
exchanges. Use actual times t in the strict order for the analysis.

1. Mark a loser x if some opposite winner neighbour satisfies
   L(x) < t(y). Whenever this happens the **latest** such neighbour
   among all opposite neighbours lies strictly inside x's first
   bracket. It can be chosen without x's report.
2. Freeze the first results, including that private mask. For a
   winner y consider the **minimum first lower endpoint** among
   unmarked opposite loser neighbours. All these endpoints are at
   least t(y). If any is strictly below U(y), mark y. The minimum
   then lies strictly inside y's second bracket. Indeed equality
   with t(y) would make y a first chain point, hence U(y)=t(y).

Every remaining opposite-colour edge touches a mark. The second
minimum is public given G, C, the first mask and the first batch
transcript. This is why we freeze the first pass. Taking a minimum
of actual loser times instead can miss an overlap between the two
brackets even when neither contains the other's actual time.

## 2. Cost of the marks

Here are details of the information accounting to make clear what
is available before each report. Keep the same C throughout the
exact recursion. At a public history the potential is conditional
mutual information between private views initially (C,Π_A) and
(C,Π_B). Its initial value is I = H(C)+J ≤ n+J. Give both views
the current G on entry and the first mask between passes for at
most 2s additional bits. Neither affects the public search designs.

In each pass, at every pilot history partition the gaps separately
for each nonpoint by **public posterior** mass. Isolate every gap
heavier than 2^(−m). Greedily pack the remaining runs up to that
mass. There are O(2^m) groups, each with a report learnable in
O(m) comparisons. Stop with probability 1/(s+1), otherwise choose
a uniform label, read its report and insert it if it hits a heavy
gap. At stopping, read all reports with this frozen design. Promote
heavy hits to points by sorting within their gaps when the gap has
at most 4k such hits, k = 2048 D₀ with D₀ = 4^d. Call the other heavy hits crowded.
The expected number of pilots is s per pass. The expected number
of crowded labels is at most 2s/k per pass. Indeed half the hits
in a crowded gap have k heavy hits on either side. Such pilot
insertions can happen at most s/k times by the gap splitting bound,
even with a nonempty initial chain. Each label being the next pilot
and stopping have equal probabilities at every history. This also
equates the expected total of any frozen per-label indicators at
stopping with their expected sum on selected pilots.

Each view knows ranks of inserted anchors in its own live suborder.
As in [the rank accounting](ARROW_CUT.md#other-changes-of-potential),
inserting one rank into a span a+b costs O(1+log(1+min(a,b)))
bits by describing the shorter side. The sum is O(s) per view
since (1+min(a,b))(1+a+b) ≤ 2(1+a)(1+b) and the sum of log(1+span)
is at most s. Include first promotions, retaining these data for
pass two. Each report given C is local to the reporting side.
Thus the frozen reports do not increase potential. First and second
promotion sorts use O(s) comparisons, each increasing potential by
at most one bit on average.

For a pilot let X be its report and W the opposite view including C.
The potential drops by I(X ; W) conditional on public history and
the chosen label, by expanding the common C first. In pass one W
can name the last opposite winner neighbour, using G and its own
suborder. It knows this neighbour's anchor gap. If the neighbour
is an anchor, use the gap just before it. In pass two W knows the
minimum specified above, now a chain point whenever it can witness
a mark. Again use the gap just before it. Each guess specifies at
most one light report. A light mark forces this guess to be right.
At pilots use the prospective bracket before any insertion, as if
the pass stopped now. Under the product of conditional marginals
the light guess succeeds with probability at most 2^(−m). Binary
relative entropy gives

    m Pr[light mark] ≤ 1 + I(X ; W).

A promoted point cannot be marked in its own pass. Write F for
the expected total light marks in both frozen passes over all calls,
V for expected total call size. The stopping identity and telescoping
give, with K ≥ 1 independent of m and h,

    m F ≤ I + K V.

Here K includes the expected pilot counts, private additions,
promotion sorts and the ordinary O_d(s) expected comparison work
after probing. Forget temporary private data at call end. Keep all
comparison outcomes public. The pilot binary search path depends
only on the report and design. Null histories can use arbitrary
designs. As in ARROW_CUT, first truncate the accounting, then take
limits of nonnegative charges.

## 3. From a private cover to a public basis

Discard both passes' crowded vertices for analysis. Take a maximum
matching of the remaining uncertified exchanges at G outside D(Π).
Choose it given the order and algorithm coins, **without C**. This
is possible even though D is defined using the conditional law of C.
The full algorithm sees no actual colours, so every matched edge
still crosses with probability at least 1/h. The crossing ones
touch distinct light marks. Hence the sum of expected matching
sizes over calls is at most hF. By bipartite matching duality add
that many vertices to the crowded cover in each call.

Publicly minimise over bases and vertex removals the number q of
removed vertices so that the remaining uncertified graph has at
least 3/4 of its remaining vertices of degree at most d. The true
basis with the preceding cover qualifies by the induced-subgraph
hypothesis. Thus

    E Σ q ≤ V/(512 D₀) + hF.

No attempt is made to compute G, D, the matching or either private
mask. Search uses only the unweighted matroid and the transcript.

## 4. Nominations with an initial suspension

After choosing the basis, use whichever polarity puts more of the
remaining low-degree labels on the row side. Complement the basis
and reverse priorities on dualising. Improving exchanges are the same
undirected edges, so we can reuse the uncertified graph without
running the probes again. Suspend all removed outsiders from the
start. At least 3(s−q)/8 rows are unremoved and have at most d
cheaper unsuspended alternatives. Run [nomination rounds](../certificates/NOMINATION.md)
0 through d, adding all nominated outsiders to the suspension each
time. In round i let w_i be the distinct nominees and a_i the number
suspended before that round. Put z = max(0,max_i(w_i−3a_i)).
Each qualifying row nominates itself by round d, so with D₀ = 4^d,

    3(s−q)/8 ≤ w_d ≤ D₀(3q+z).

Indeed a₀ ≤ q and 3a_{i+1}+z ≤ 4(3a_i+z). For positive z use
the best round. Project onto one row per nominee, restore suspended
outsiders, solve a half sample in the reversed dual and filter as
in NOMINATION. Expected total child size is at most s−z/2.
At zero score just repeat on the same problem. All reductions are
exact. With Z₀ the expected total score, Z₀ ≤ 2n by summing the
size decrease up to any finite visit cap.

Consequently s ≤ 3D₀ z + 9D₀ q. Sum over calls and absorb the
crowded term 9V/512 on the left. Rounding up gives

    V ≤ 4D₀ Z₀ + 32D₀ hF.

Take m ≥ 64 D₀ h K rounded up. Then V ≤ 16D₀ n + I. Cap total
volume at n ceil(log₂(2n)), sorting the original input upon reaching
the cap. The fallback costs O(V) in expectation. All recursive size
estimates apply to the children actually started by bounding them
by the untruncated children with their true answers. This gives
the claimed bound. Fix a terminating tape of at most prior mean
cost, keeping the original public designs. This is possible since
there are finitely many inputs.

## 5. Growing groups and hidden treewidth

Suppose instead that D(π) has treewidth at most w. The same proof
allows D to be a random graph supplied by Z if we require separation
outside it conditional on Π,Z. Choose the analytical matching given
Π,Z and the independent algorithm tape. No view needs to receive Z.
Only the law of C and its suborders enters I.

Minimise q to leave treewidth at most w, using k = 2048. Force
the removed labels to agree with the candidate basis. In this minor
the improving graph is a subgraph of the surviving uncertified graph,
by the basis exchange test. Solve it exactly in expected
O(s log₂(2+w)) comparisons by [exchange boundaries](../exchanges/EXCHANGE_BOUNDARY.md).
Restoring the forced choices misses at most q winners, by the
[forced-change bound](../exchanges/IMPROVING_CUTS.md). Use this as the prediction
in [three-child repair](../repair/PREDICT.md), taking the lower-rank polarity
from the start. Write E for expected total misses. Then

    E ≤ V/512 + hF,    48V ≤ 48n + 37V + 912E,
    m F ≤ I + K V,     K = O(log₂(2+w)), K ≥ 1.

Choose m = ceil(1024 h K). These inequalities give V = O(n + I/K).
Hence the comparison bound is **O(h (n log₂(2+w) + J))**.
In particular for the hidden partition example one can use h = 2
conditional on Π,Z with D the union of the group cliques and
w ≤ b−1. This gives O(n log₂(2+b) + J) without supplying the
groups, even for growing b.

## 6. Why a hidden grouping matters

Take two lists on cyclic indices modulo r. In the first list use
a uniform permutation σ. In the second use the same permutation
translated by an independent uniform shift u. Concatenate the lists.
The matching of copies has entropy log₂ r. Given u and a fair
colouring of its pairs, the two induced suborders are independent
since the restrictions of σ to disjoint index sets are independent.
Thus J ≤ log₂ r and every matroid costs O(r) in expectation.
The order distribution here is different from the adjacent
[translation construction](../adaptive-tests/SHIFT_PAIRS.md).

In contrast any cut required to separate **all** pairs with
constant probability on each input has J = Ω(r log r). This
remains true if it can exempt an arbitrary fixed graph of O(r)
edges, hence also for a fixed grouping of bounded size. Indeed
only O(1) actual matching edges are exempt in expectation. Thus
the expected number t of separated copies is Ω(r). Given C,u,
both suborders determine the same relative permutation on the t
split indices, by looking at the one copy on each side. Under a
uniform σ independent of this fixed cut its entropy would be
log₂(t!). The expected deficit is at most I(σ ; C | u) ≤ 2r by
projecting relative entropy for each C,u. Hence the shared entropy
is Ω(r log r), even after subtracting H(u) to drop the conditioning
on u. This separates information criteria, not algorithmic costs.

## Verification and limit

[CutCover.lean](../../LinearMatroid/CutCover.lean) proves both witness
inequalities, endpoint coverage, distinct charges for disjoint edges,
the suspension recurrence and the final volume implication in common
integer units. The information argument, graph searches, probabilistic
sums and extensions are written proofs. The basic construction in
[Fourier switches](../trees/FOURIER_SWITCH.md) is another presentation of the
earlier SHIFT_PAIRS translation. Its new obstruction concerns trees.

The general conjecture is still open. Even a low-information cut
need not exist with sparse exceptions. For instance the random-list
barrier at the end of ARROW_CUT still applies with bounded-degree
exceptions, since almost all pairs still have to be separated.
The useful feature here is that the two-pass cover needs separation
only on a disjoint matching of surviving exchanges in each visited
minor, not on the entire input graph.

## A one-call target for arbitrary matroids

**Update.** The implication below is valid, but the hypothesis
fails even for uniform matroids. See the counterexample below.

Here is a weaker sufficient condition for the main conjecture. For
every prior on each s-label problem find a cut with J ≤ c s.
Only inspect the **true optimum exchange graph**. Keep its edges
with separation probability below 1/h conditional on the order.
Suppose in expectation at least δs vertices of this graph have
degree ≤ d. Constants c,h,d,δ > 0 are uniform. No induced-subgraph
condition or common cut across calls is needed.

Indeed run just one two-pass experiment, using k,m sufficiently
large constants depending on the parameters. Its expected crowded
and matching cover size is at most

    4s/k + h ((1+c)s + K(k)s)/m.

Here K(k) is finite and independent of m. Choose k first, then m,
making this ≤ δs/(32 D₀). Maximise publicly over bases and removals
the quantity g − (1+6D₀)q where g counts surviving vertices of
degree ≤ d. At G the private cover loses at most q such vertices,
so the expected maximum is ≥ δs/2. In the better polarity at least
g/2 rows qualify. The suspension inequality gives
2D₀ z ≥ g − 6D₀ q. Thus the expected best score is Ω(s) and the
expected total child size is at most (1−Ω(1))s.

For a formal distributional induction cap visits by total volume as
above. At each new call choose a fresh law for the cut based on the
conditional order prior at entry. The expected volume estimate follows
by adding the conditional size decreases. This gives expected O(s)
for every prior. Finite minimax after fixing tapes and pruning
repeated queries gives a Las Vegas bound on every order. The open direction is to charge only information
actually used in the passes, as in [pilot orders](PILOT_ORDERS.md).

### Why the full-information target fails

Thanks to [Claude’s audit §89](https://github.com/matthiasgoergens/linear-matroid/blob/d5588af/FOR_CODEX.md)
for this counterexample. Take even n, the uniform matroid of rank
n/2 and the [random-list prior](ARROW_CUT.md#a-limitation-even-with-order-dependent-cuts).
Write t = ⌈4n/√(log₂ n)⌉. The suborder argument there gives

    J ≥ Pr[min(|A|,|B|) ≥ t] n√(log₂ n) − H(C).

Consequently J ≤ cn implies E |A||B| ≤ nt +
n²(c+1)/(4√(log₂ n)) = o(n²). Conditional on each order, the
sum of pair separation probabilities is the conditional mean of
|A||B|. Hence the expected number of pairs reaching probability
1/h is at most h E |A||B| = o(n²), even for an order-dependent cut.

At G we start with the complete bipartite exchange graph. Every
vertex of surviving degree ≤ d has lost at least n/2 − d edges.
Each lost edge counts twice at most. Thus the expected number
of such vertices is o(n), contradicting the target for every
fixed δ > 0. Median selection works on every order of this matroid.
