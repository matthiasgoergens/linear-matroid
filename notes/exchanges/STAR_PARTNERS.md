# A cheap optimum with many unpredictable symmetric partners

[Certified pivots](CHANGED_PIVOTS.md) extend the matching argument below to arbitrary bounded components and give a separate bound for paths and cycles.

The final sufficient condition in [private spectral tests](PRIVATE_SPECTRAL.md)
fails, even on simple connected binary matroids. Every changed label
can have a **unique** symmetric exchange partner, yet the sum of
individual partner entropies given one whole input order is
Θ(n log log n). The joint vector costs only O(log log n) bits.
That many comparisons suffice for the optimum on this prior.

The example also attains a general bound on how rarely a fresh
answer can repeat the membership change of a matched pair.

## The binary matroid

Take 2k points, k ≥ 2. Labels are all k-subsets, so n = binom(2k,k).
Use binary columns indexed by these labels, with rows the (k−1)-sets.
Column S has ones at its facets S−a for a in S. For each point i
write Bᵢ for the star of labels containing i.

The columns in Bᵢ are independent. Each has a private row obtained
by removing i. For S outside Bᵢ we have

    column(S) = XOR over a in S of column(S−a+i).

On a row avoiding i, exactly the original entry remains. On a row
containing i, any contributing term is paired with the term
deleting the other missing point. Thus each star is a basis and
the displayed sum gives **all** exchanges for S at that basis.
Columns are distinct and nonzero. The matroid is connected since
two labels differing by one substitution occur together in the
circuit of facets of their union, and substitutions connect the layer.
This is another presentation of the binary [disjoint switches](../lower-bounds/SWITCH_ADVICE.md)
in one block, singling out one star as coordinate columns.

Take X in Bᵢ − Bⱼ. To exchange X at Bᵢ with Y in Bⱼ − Bᵢ
the term producing X from Y has to delete j. Hence

    Y = X−i+j.

The inverse substitution works at Bⱼ. Even one-sided exchanges on
the difference form exactly this matching.

## High uncertainty with no choice of witness

Choose I uniformly, put Bᵢ first when I=i, and break ties within
both groups publicly. The empty transcript is a valid posterior
experiment. Take an independent second index J. Each label changes
with probability 1/2, so the expected symmetric difference m is n/2.

Given the entire first order and a label X, the partner L_X is
blank with probability 1/2. Conditional on change, J is uniform on
k points and each gives a different partner. Thus

    Σ_X H(L_X | P) = n (1 + ½ log₂ k).

The full vector even determines J given I, since it identifies
the changed labels. Its conditional entropy is log₂(2k).
The same example hides the designated edges from private lists.
For each directed label pair, its masked transition matrix on the
indices is either zero or a single symmetric off-diagonal pair of
entries 1/(2k). Indeed the two set differences identify the two
points. Its operator norm in the uniform measure is exactly 1/(2k)
when nonzero. No probes were required to obtain this small norm.

Yet comparing X to its complement tests I ∈ X. Every balanced
bipartition is available, and after the first comparison eliminated
points can pad any desired half of the survivors to size k.
So ⌈log₂(2k)⌉ comparisons suffice. This disproves the proposed
uniform bound for **all** posterior couplings. It does not refute
the spectral estimate or the linear optimisation conjecture.

## A general limit on rare membership changes

Let A,B be **any coupling** of random bases with the same marginal
law. For each outcome match A−B bijectively to B−A, with arbitrary
extra randomness if desired. The matching may use the full orders.
Write J for these directed edges, m = E |J|, and take a fresh
independent basis C of the same law. Define

    r(x,y) = Pr[exactly one of x,y lies in C],
    u(x,y) = Pr[x outside C and y in C].

**Theorem.** For n ≥ 2,

    E Σ_{xy in J} 1/r(x,y) ≤ n log₂ n / 2,
    E Σ_{xy in J} u(x,y) ≥ m² / (n log₂ n).                     (1)

No exchange assumption is needed. Only edges with r > 0 can occur.

To prove the first inequality take an iid sequence of copies of
the coupled experiment. Split the labels successively by their
membership bits in the first basis of each copy. At step h count
those edges of its matching whose endpoints were still together
before this step. In a cell split into sizes a,b we can count at
most min(a,b), since the edges are disjoint and cross the split.
The total over all steps is at most n log₂ n / 2. Indeed the drop
of the sum of cell sizes times their binary logs is at least
2 min(a,b) by concavity of binary entropy. Equivalently the
integer bound n⌊log₂ n⌋ follows by charging the smaller child.

Conditional on the current experiment an edge survives the previous
h−1 splits with probability (1−r)^(h−1). Sum the geometric series.
There is also a finite proof. Give pair xy weight equal to its
expected matching multiplicity divided by r(x,y). Within any
current cell the expected crossing weight of a fresh membership
split equals the expected number of matching edges inside the
cell. The latter is at most the expected smaller child size.
Whenever any pair of positive weight remains we can choose a
nontrivial split with crossing weight at most the smaller size,
since trivial splits contribute zero to both sides. Recurse on
both children. This yields the same capacity bound.

For the second inequality, Cauchy–Schwarz gives

    m² ≤ (E Σ 1/r)(E Σ r).

The two directions contribute equally in expectation. With p the
membership marginals, their difference sums to
Σ_{x in A} pₓ − Σ_{y in B} pᵧ, which has mean zero. This proves (1).

In particular if m ≥ δn the average probability of seeing the same
change again, sampling an occurrence from the expected matching
counts, is at least δ/log₂ n. In the example above m = n/4 and
every matched pair has u = 1/(2k). This is sharp in order.
The fresh basis need not admit the reverse exchange.

## How many candidates can share so few tests?

For t distinct candidate bases suppose that, at each candidate A,
each feasible exchange x → y points to at most L candidates
containing y but not x. Choose A,B independently uniformly and a
perfect [feasible matching](EXCHANGE_PACKING.md#a-feasible-inversion-matching)
at A. Then u ≤ L/t on every matched pair. If m ≥ δn, (1) yields

    t ≤ L log₂ n / δ.

The stars attain the order for L = 1. In fact there is rigidity
at L = 1. Write S_x for the set of candidates containing x.
In any feasible matching from candidate i to j,

    S_y − S_x = {j},      i in S_x − S_y.

Thus |S_y| ≤ |S_x|. The sum of the sizes on each shore is fixed,
and a reverse feasible matching gives the reverse inequality.
Consequently every matched pair satisfies S_y = S_x−i+j.
For any nonempty proper signature containing i but not j, the
matching gives a bijection to the labels with that swapped signature.
Iterating shows that all signatures of any one size occur with the
same multiplicity. This classifies the incidence table under the
stated hypothesis, without determining the matroid outside the table.

## Why induced differences are easy more generally

Take any reference basis A. Suppose only that the fundamental graph
at A induced on A−G and G−A is a matching, for actual optimum G.
Compute the cheapest element of every fundamental cocircuit of A,
including its basis member. Compute also the dearest element of
every fundamental circuit, including its outsider. This costs
expected O(n) comparisons by [batched extrema](../../THEORY.md#verification-and-sampling).

Every minimum is a genuine winner and every maximum a genuine
loser. For a lost member x of A its minimum must therefore be
an outsider in G−A. For a gained outsider y its maximum must
belong to A−G. Because the induced graph is a matching these
are inverse maps. Hence we recover exactly the changed labels
by collecting all outsider minima and all insider maxima.
The algorithm needs no guarantee on degrees outside the changed
submatrix. This explains why the stars remain easy even without
the special order placing winners first.

## Formal scope

[StarPartners.lean](../../LinearMatroid/StarPartners.lean) checks
the private-row identity, the one-or-two contribution calculations,
the forced substitution and its inverse, uniqueness of the point
address, the integer splitting-tree budget, the weighted second
moment step in (1) and the substitution test on signatures. The passage from
binary columns to matroid statements, entropy and coupling arguments,
rigidity and extrema algorithm are written proofs.
