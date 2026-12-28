# Random minors as quantitative basis improvement

Minimise in a strict order. Write r for rank and n > 0 for size.

## Three independent outcomes per label

Keep with probability p, contract with probability c and delete with
probability 1−p−c. Write K,C,D for the three parts. The rank on K is

    R = rank(C ∪ K) − rank(C).

For fixed 0 < p < 1 one can always tune c to give E R = pr. Couple by
choosing K first and growing C among the remaining labels. Diminishing
returns makes R nonincreasing, and its expectation is a polynomial in c.
At c = 0, K contains on average pr members of any fixed basis. At
c = 1−p, C contains on average (1−p)r, giving the opposite bound.
This matches the ratio of expectations. Conditional on a nonempty K
one can also tune E[R/|K|] to r/n by the same argument conditional on
each positive size at the endpoints.

Density alone does not certify membership. In a parallel pair, deleting
the cheaper partner makes the dearer one a local winner. Contracting the
dearer partner makes the cheaper one a local loser. On m disjoint pairs
with c = (1−p)/2, E R = mp by symmetry, yet the expected number of
wrong local predictions on kept labels is mp(1−p). Each pair contributes
one error on exactly those two events with the other partner kept.
One can even have both errors with exact density 1/2 by taking one
pair of each kind.

## Freeze a candidate basis instead

Start from any basis B. Choose a free set K and put

    C = B − K,     D = (E − B) − K.

Solve the minor on K exactly and adjoin C to its optimum to get B′.
This optimises over bases agreeing with B outside K. The minor rank
is exactly |B ∩ K|. Freeing fixed fractions of B and its complement
preserves density exactly when the counts are integral. Independent
p-coins for K preserve it in expectation conditional on any positive
sample size. The contract/delete decision depends on B.

For a cheap prefix L define the deficit

    d(B,L) = rank(L) − |B ∩ L|.

**Theorem.** Suppose each basis label is free with probability a and
each outsider with probability b. Require independence between the two
random subsets, allowing arbitrary dependence within either side. Then
for every prefix L,

    d(B′,L) ≤ d(B,L) on every run,
    E d(B′,L) ≤ (1−ab) d(B,L).

One minor solve serves every threshold. The pointwise inequality follows
because B is feasible and greedy maximises every prefix count on this
face. The expectation bound holds separately at every threshold.

### Proof

Put P = B ∩ L and d = d(B,L). Extend P inside L by d outsiders J to
span L. Complete P ∪ J to a basis using labels of B, omitting exactly
d expensive members U of B. This witness depends on L and is never
computed by the algorithm.

First expose the free basis labels. Write F for the expensive frozen
members of B. The maximum improvement with all cheap outsiders available is

    g = rank(P ∪ F ∪ L) − rank(P ∪ F).

The witness basis shows that (P ∪ F) ∪ J has nullity at most |U ∩ F|,
since removing those labels gives a subset of the witness. Thus
g ≥ d − |U ∩ F|, of expectation at least ad. Now fix g cheap outsiders
extending P ∪ F independently. In expectation bg of them are free.
All such free labels can be included together with P and F, then
completed using B, so the minor optimum improves by at least that many.
This proves the claim without any simultaneous exchange assumption.

For disjoint pairs with B taking the dearer member of each, improvement
in a pair requires both labels free and then always occurs. Putting all
cheap partners first gives equality at the middle prefix. In particular
the factor for independent half sampling is exactly 3/4 in the worst case.

### Four deterministic minors

Split B arbitrarily into two groups, and likewise the outsiders.
Free one group on either side, giving four choices. The sum of the four
improvements is at least d at **every** threshold, by the theorem with
independent fair group choices. Equal splits give half-size, half-rank
minors when both sizes are even. There need not be one choice that is
best at every threshold.

[Freeze.lean](../../LinearMatroid/Freeze.lean) gives a direct rank proof.
For expensive frozen set F and free cheap outsiders X the gain is

    rank(P ∪ F ∪ X) − rank(P ∪ F).

The theorem count derives this from the minor greedy tally and the
cardinality identity on subsets of B. The theorem four first combines
two outsider groups by submodularity. Combining the two complementary
frozen sets then gives the required bound using the basis rank identity.
The probabilistic statements and general a,b proof are written arguments.

## What improves, and what remains open

The bound applies to the sum of all prefix deficits, an integer at most
nr, accessible to the analysis without sorting. It also applies to the
objective gap for any increasing numerical realisation of the order by
weighting each prefix deficit by the next weight gap. Repeating with
fresh half samples gives probability at most nr(3/4)^t of still being
suboptimal after t rounds, by the integer potential. This is a bound on
rounds with exact minor solves. It supplies neither a stopping test nor
a linear comparison bound.

In particular, even a constant fraction of the objective gap need not
identify a single specified safe contraction. The frozen labels may be
wrong. The [one-sided Borůvka target](../projections/PARTIAL_STEP.md) asks for certified
membership. Here we get quantitative improvement of an arbitrary basis,
which is a different possible starting point for a repair algorithm.

[Random release and LP prices](../layouts/RELEASE.md) studies the whole sequence
of nested free sets, with a uniform upper bound and a laminar obstruction.

[Parallel nominations](../repair/PREFIX_REPAIR.md) give deterministic additive
progress at every deficient threshold without a recursive minor solve.
