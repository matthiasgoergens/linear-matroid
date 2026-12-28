# The algorithm need never see the circuit

The [wire gap theorem](WIRE_GAP.md) allowed a basis chosen after
preparation and a circuit correct wherever the transcript left an
exchange unresolved. We can drop the requirement to learn those
directions. **Only the entries where the outsider really is cheaper
than the basis label have to agree.** The circuit, its field and
even which entries matter can all be hidden from the solver.

The qualification about choosing a basis is crucial. The algorithm
still needs a reference basis B in expected linear comparisons.
Allowing its existence in hindsight would trivialise the hypothesis
by taking B optimal and using the zero map.

## Theorem

Fix constants h and C. On each nonempty minor of size n choose a
basis B as above. Suppose that for the actual strict order, in some
representation [I | A] at B, there is a matrix D with

    D(b,x) = A(b,x)  whenever outsider x is cheaper than b,

including the zero entries there, computable as a linear map by a
depth h circuit on at most Cn wires. Then the optimum is obtainable
in expected O(n) comparisons on every input. Structural work is free.
It suffices that the promise hold with a fixed positive probability
over the choice of basis, adjusting constants below.

To orient the problem, take at least n/2 outsiders, dualising with
reversed order if necessary. Transposing the circuit and changing
sign preserves the specified entries in the new coordinates, with
constant overhead [as before](WIRE_GAP.md#theorem). We want a
circuit taking row inputs to outsider outputs, so transpose the
resulting matrix map once more. Dedicated input and output nodes
allow reversal by summing weighted paths.

Here is the **field-free** hypothesis that suffices instead. In
some extension of the current matroid take a depth h DAG with at
most Cn wires from basis inputs, each gate spanned by its inputs.
For each outsider x write

    L(x) = {b ∈ B cheaper than x}.

Require x to be spanned by L(x) and the associated output gate.
In the matrix case adjoin vectors for the computed forms. The
difference between each output and x is supported on L(x).
In this formulation require the extension directly in the chosen
polarity with at least n/2 outsiders. No transposition of abstract
extensions is assumed.

## A weaker rank test using simultaneous failures

For any k ≥ 0 put

    Dₖ = k+1,     aₖ = 1/(8 Dₖ 4^k),
    jₖ = 96 · 2^k Dₖ / aₖ,    pₖ = 1/jₖ².

Suppose there is a hidden k in a fixed finite range 0,…,K, at
least n/4 good outsiders, and for each good x a set Tₓ of at most
k basis labels. Call U of good outsiders a simultaneous failure if
every x in U raises rank over

    L(x) ∪ (U − {x}) ∪ ⋃_{y ∈ U} Tᵧ.

The rank test is that the largest such U has size at most

    n pₖ^(k+1) / 16.                                          (1)

The T's need not be correct span explanations, even individually.
We include **all** the other labels and lists, even those coming
later. For instance let x₁ and x₂ be parallel copies of distinct
basis labels b₁ and b₂ respectively, both outsiders before both
rows. Put T₁ empty and T₂ = {b₁}. Both fail in sequence, yet the
second list prevents simultaneous failure of the first.

The extension hypothesis implies the test. For a fan-in cutoff s
put k = s^h. Use the [uniform gap lemma](WIRE_GAP.md#1-a-gap-that-can-be-as-wide-as-needed)
with upper threshold at least 16 C / pₖ^(k+1). Some bounded s
leaves at least half the outputs good. Tracing their inputs back,
stop at the first gates of fan-in greater than s. Each such gate
costs at least the upper threshold in wires. Contract all distinct
stopping gates in the extension and restrict to the original labels.
The resulting quotient Q loses at most the bound in (1). Each good
x is spanned in Q by L(x) and the at most k surviving row leaves Tₓ.
This follows recursively by replacing gates by their inputs.

To bound a simultaneous failure, start with all its lists and scan
its members in increasing order, adding L(x) before x. These cheap
row sets are nested. Every x raises original rank and adds no
quotient rank. The monotone difference of the two ranks pays for
all of U. The gap lemma bounds K in terms of C,h alone, even though
the successful cutoff may depend on the unknown order.

## How to use the test

Fix k for a moment and abbreviate its constants by D,a,j,p.
Run [hidden sampling](HIDDEN_SAMPLE.md) on B. Include every label
independently with probability p in a common sample S. In the analysis
a good x misses if it raises rank over

    (S − {x}) ∪ L(x) ∪ Tₓ.

Charge the miss if x and all of Tₓ are sampled. The miss test ignores
these coins. The charged set is a simultaneous failure by diminishing
returns. Thus (1) bounds expected misses by n/16. Even after excluding
sampled outsiders, at least n/8 good nonmisses remain in expectation.
This argument replaces the quotient assumption in hidden sampling.

For clarity the rest of a trial works as follows.

1. Freeze S. Form a greedy basis of the unfrozen rows after contracting
   the frozen labels. Freeze every omitted row for the next attempt.
   Do this D times. At most the number of sampled outsiders are omitted
   each time, since the rows were independent. The disjoint omission
   sets avoid any fixed Tₓ in at least one attempt.
2. Choose an attempt uniformly. Join its greedy row basis to an
   unweighted basis I of the frozen set, obtaining a basis F of M.
   For each surviving good nonmiss x whose list avoided the omissions,
   its fundamental circuit uses only I, cheaper rows and Tₓ. Indeed
   after contraction the greedy rows span each cheaper row prefix.
   Writing g for the number of such labels, E g ≥ n/(8D).
3. In the reversed dual with basis E−F suspend I. For D rounds take
   the cheapest unsuspended label in every fundamental row and suspend
   all new nonbasis nominees. Each batch uses expected O(n) comparisons
   by shared set minima. Pick the largest score z = w−3u, or zero
   if better, where w counts distinct nominees and u prior suspensions.
   Every credited x nominates itself by the last round. Thus
   g ≤ 4^k(3|I|+z) pointwise by the
   [nomination recurrence](NOMINATION.md#1-suspend-repeated-nominees).
   Since E|I| ≤ Dpn, we have E z ≥ 3an/4 when k works.
4. Use the [projection and half-sample](NOMINATION.md#2-keep-one-row-per-distinct-nominee)
   for the best round, retrying the unchanged problem at zero.
   Its expected child size is at most n−z/2 conditionally. This
   step is exact regardless of k or the hidden test.

In step 1 solve each row problem in its reversed dual, of rank at
most the number of sampled outsiders. Recursively solve a 1/j sample,
filter and solve the survivors. The expected total training child
size is at most D(n/j + 2jpn) = 3Dn/j = an/(32 · 2^k).
This bound holds even when the guessed k fails.

## Choosing k without knowing the gap

A uniform guess could spend more on training at the wrong cutoffs
than it saves at the right one. Choose k with probability

    (1/aₖ) / Z,     Z = Σ_{i=0}^K 1/aᵢ.

The expected training child size is at most n/(16Z) by geometric
summation. Any one successful k saves at least 3n/(8Z) in step 4
after weighting. The other choices never cost extra there.
Total expected child size is at most (1−5/(16Z))n. The local cost
is expected O(n) since K is fixed. Fresh randomness on every minor
and geometric summation prove the assertion, including almost sure
termination even with retries. If the basis promise holds with
probability only ρ, shrink aₖ by a factor ρ in the definitions
before choosing the gap. The successful saving after averaging over
the basis choice still suffices, with the same training estimate
in the new units.

## What remains

To apply this universally one needs to choose reference bases cheaply
so that the simultaneous failures are small on some positive fraction
of the outsiders. There is an alternative way to recognise the obstruction.
For every row subset R contract R, admit all good outsiders with
Tₓ ⊆ R, and run greedy on these outsiders together with B−R.
**The maximum number of winning outsiders over these experiments
equals the largest simultaneous failure.**

Indeed the winning outsiders form a simultaneous failure. Each x
raises rank over the cheaper rows and earlier winners with R frozen.
Later winners are independent even over the entire prefix through x,
so they cannot spoil its rank gain. The combined lists lie in R.
Conversely for a simultaneous failure U contract the union of its
lists. With just U admitted all of U win. Adding other admitted
outsiders cannot increase the number of winning rows by diminishing
returns and the total rank stays fixed since the rows span. Thus at
least |U| outsiders win. At k = 0 taking R empty suffices since
further contraction can only suppress outside winners.

[HiddenWires.lean](../../LinearMatroid/HiddenWires.lean) verifies the
simultaneous failure lemma and the full finite expectation inequality
for arbitrary lists and contexts. [HiddenSample.lean](../../LinearMatroid/HiddenSample.lean)
and [WireGap.lean](../../LinearMatroid/WireGap.lean) check further ingredients.
The circuit application, minor operations and randomised recursive
composition are written proofs. [Small checks](../../scripts/check_hidden_sample.py)
now explicitly enumerate simultaneous failures.

[Testing hidden targets](HIDDEN_TARGETS.md) gives another way to
relax the reference basis requirement. In the bounded improving
degree case we can search a menu of exp(O(n/log n)) bases without
specifying the useful fraction of each basis.
