# Three arc-disjoint covers by increasing paths

[Four arc-disjoint covers](FOUR_PATHS.md) follow from a bipartite deletion bound for fundamental exchanges.

Take two complementary bases. Draw an arc from a cheaper outsider
to each dearer row it can replace, in both directions of reference.
How many paths do we need to cover the labels **three times**, each
time by vertex-disjoint paths, using no arc twice? Count isolated
vertices each time. Write p₃ for the minimum total.

For every fixed order and ε > 0, expected O_ε(n) comparisons suffice
to specify an auxiliary rank-s matroid on u labels with all optimum
members lifting to the original optimum and

    E[2s − u] ≥ p₃/6 − εn.

Neither the paths nor the improving arcs are given. We only need
the two bases and the unweighted matroid. This strengthens the
[ordinary path benchmark](IMPROVING_PATHS.md) with no reservations,
since p₃ ≥ 3p₁. It does not subsume the version with two reservations.

For a strict gap use the binary matrix [I | T] of rank r, with T
lower bidiagonal with diagonal and subdiagonal ones. Order the labels
row₁, column₁, row₂, column₂, … . Column i can improve only row i+1
when i < r, and no row when i = r. Row i can improve column i since
the inverse has diagonal ones. Hence p₁ = 1, yet p₃ ≥ 3r−(r−1)
just counting missing predecessors at row heads.

## Why three?

Fix one reference basis B. Minimise with strict tie breaking.
Use the supports and certified predecessors of [improving paths](IMPROVING_PATHS.md).
For S ⊆ B let dₓ(S) count support rows in S dearer than outsider x.
Once S is chosen, we can afford **two such rows for free**, even
when their identities were unknown at the time of choice.

Use three [set maxima](../../THEORY.md#verification-and-sampling)
batches on the restricted supports, removing each maximum before
the next batch. Compare the results with x. This finds the set H of
columns with at least three hits. For every other column it certifies
all but at most two support rows in S cheaper than x. Contract B − S,
pay for H and apply the [two forests](../graphic/PREDECESSOR_FOREST.md)
to S and the unpaid columns as in the previous proof. We get

    s = |S|,     u ≤ |S| + |H|.

So at density ρ it suffices to maximise (1−ρ)|S| − ρ|H|. The charge
0,0,0,1,1,… at degrees 0,1,2,3,4,… has increasing marginal cost
at the third hit. Replace it by a concave upper bound and put

    h₃(B) = max_S [(1−ρ)|S| − ρ Σₓ min(1,dₓ(S)/3)].

The next lemma gives E[s − ρu] ≥ h₃(B) − εn. The first two hits
are discounted during search and completely free in the final
filter. With e = 0,1,2 publicly reserved rows per column, omit
them from d and use divisor 3−e. This works even for different
e at different columns. More generally any nonnegative public arc
prices totalling at least one on every triple of a column suffice.

## Capped costs on a hidden graph

For n labels split into rows and columns, give each proposed arc
x → i a public rational price wₓᵢ in [0,1]. It counts only if x is
cheaper than i. Put μₓ(S) equal to the sum of counted prices into S.
For rational aᵢ,bₓ in [0,1] we can return S with expected score
within εn of the maximum of

    Σ_{i∈S} aᵢ − Σₓ bₓ min(1,μₓ(S)).

The expected comparison count is O_ε(n) on each input, independent
of the price granularity and proposal count. Public work is free.
We do not need to evaluate the score on the returned S.

**Sketch one column.** Choose integers L ≥ max(1,2/ε), t = 2L,
D = 16L². Make tD buckets. Independently for every bucket and arc,
put that proposal into that bucket with probability wₓᵢ/t. Call a
bucket occupied when some counted proposal into S lands there.
For fixed S let Y count occupied buckets and Q = min(1,Y/D).

Then E Q ≤ c = min(1,μₓ(S)) by the union bound and truncation.
Also E[(c−Q)₊] ≤ 1/(2L). To see this, reduce counted prices
arbitrarily to total c, coupling by the same uniforms. This can
only decrease occupancy. For the reduced experiment the probability
of a hit in a bucket is between c/t − c²/(2t²) and c/t by the
two-term inclusion-exclusion bound. Thus the reduced count has
mean between D(c−1/(2t)) and Dc and variance at most D by
independence. Mean absolute deviation is at most √D. Truncation
above one cannot increase the shortfall, giving 1/(2t)+1/√D.

**Protect against adaptive choice.** Make L independent replicas
per column and charge their average Q. For a fixed S, the losses
Z = (c−Q)₊ are independent across columns and replicas. Since
2^Z ≤ 1+Z on [0,1], the expected exponential of their sum is at
most (1+1/(2L))^(L·#columns) ≤ 2^(#columns). Sum over all row
subsets to bound E[2^(max_S Σ Z)] by 2^n. Jensen gives

    E max_S Σ Z / L ≤ n/L.

Hence even the chosen S overstates its true score by at most n/L
in expectation. For a fixed true optimiser the sketch score is at
least its true score in expectation by E Q ≤ c.

**Optimise the sketch.** Give each bucket a separate label with
the key of x. Comparisons against rows use the original tie break.
Use [submodular pivot descent](../batches/SUBMODULAR_PIVOT.md) with
one implication per bucket proposal. Retaining i requires buying
each bucket it hits on active proposals. Charge the negative of
the retained benefit plus bₓ/L times min(1, bought count / D)
per replica. This is submodular by decreasing increments, with
unit one-sided bounds. For fixed S buying just the occupied buckets
is optimal. Extra purchases only worsen the reported cost.

There are N ≤ LtD n labels and maximum matching at most n. From
the zero guess choose a power of two P ≥ (LtD+36)/ε, P ≥ 2.
The expected optimisation loss conditional on the sketch is at
most (N+36n)/(2P) ≤ εn/2. The count is O(P² log P (N+n)).
Combining the two losses proves the lemma. The constants are large
even for modest tolerances.

## From cuts to paths

For a directed acyclic graph on n labels let pₖ be the minimum
total path count in k arc-disjoint covers. On the doubled graph
give each tail and head capacity k and each arc capacity one. Then

    pₖ = max_A [k|A| − Σₓ min(k,dₓ(A))],

where A ranges over head sets and d counts arcs into A. Indeed
connect the source to tails and heads to the sink with capacity k.
For sink-side heads A, the cheapest cut pays k(n−|A|) plus the
displayed sum by choosing each tail's side separately. Augment
integrally until the residual reachable set gives a tight cut.
The used arcs split into k matchings. Complete the bipartite graph
of used arcs to k-regular by pairing missing slots with dummy edges,
allowing parallel edges. Each positive regular degree gives Hall's
condition by counting incidences, so remove a perfect matching and
repeat. Drop dummy edges. Each matching makes paths since the graph
is acyclic. Conversely any k covers supply flow kn minus their
total path count.

For complementary bases at ρ = 1/2 the doubled graph separates into
two networks. With k = 3 the formula gives p₃ = 6(h₃(B)+h₃(Bᶜ)).
Draw one reference fairly and use tolerance ε/2 to obtain the
opening claim. The same calculation gives pₖ/(2k) in place of p₃/6
with 3−k reservations per column for k = 1,2,3.

More generally take the union of the unreserved arcs across a
distribution of bases with uniform row marginal ρ, as in
[the single-cover proof](IMPROVING_PATHS.md). Fix a head set A.
At reference B use S = A ∩ B. Each column's charge is bounded by
its union charge and occurs with probability 1−ρ. Therefore

    E_B hₖ(B) ≥ ρ(1−ρ) pₖ/k.

Thus on [critical priors](../prediction/CRITICAL_DENSITY.md) even
three arc-disjoint covers must have expected total o(n) paths
for every cheap preparation of this form. We have no proof that
some preparation always forces a linear deficit.

## Checks and scope

[Lean](../../LinearMatroid/TriplePaths.lean) proves the payment and
density inequalities and the adaptive moment argument for integral
losses on finite uniform sample spaces, given the per-mask moment
bound. One can use the floor of the total loss, losing less than
1/L after averaging. Even this rounded version suffices by choosing
L ≥ 4/ε for n ≥ 1. Rational sketches have a uniform representation
by repeating outcomes. The full sketch analysis, the flow argument
and the comparison algorithm above are written proofs.

The [exhaustive check](../../scripts/check_triple_paths.py) compares
the cut formula with direct subgraph optimisation, verifies the
matching decomposition and checks the three-hit payment inequality
on every 3×3 and 4×4 bipartite graph. There are 198,144 graph and
capacity cases and 1,052,672 payment checks.

[Switching to the dual after the cut](GEOMETRIC_PATHS.md) discounts
every finite degree for fundamental exchanges.
