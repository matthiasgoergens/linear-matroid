# Comparing candidate bases without sorting the sample

Imagine a long menu of possible minimum bases. For a label x outside
a sample S, one entry might require x to cost more than every key in
{a,b,c}. Another might require x to cost less than both d and e.
To detect a conflict we only need to compare max(a,b,c) with min(d,e).
Many different sets can have the same extremum. Can we pay for the
number of distinct answers at x, even when we don't know it in advance?

Yes, up to an additive iterated logarithm per sampled label. The
main tool is a code for a whole table of ordered lists. The decoder
gets one counter per key, summed across rows. It never receives the
identity of a single row that contributed to that counter.

## Ordered jumps

Let m ≥ 1 keys have an unknown strict order. All structural computation
is free. Fix any finite family of normalised monotone integer-valued
submodular functions on the keys. In row i, scan in order and report
the list of keys that strictly increase the function. Write dᵢ for
the length of that list **on this input** and Q = Σ dᵢ². Put
b(m) = log₂(2 + log₂(m+1)).

**Theorem.** All ordered lists can be found exactly in expected

    O(m [b(m) + log₂(2 + Q/m)])

comparisons on each input, without knowing Q. We can always stop
at a sorting budget and sort instead.

For a row consisting of a family of nonempty sets, let its function
count the sets hit. Its list consists of the distinct first keys of
all its sets, in order. The answer for any set is the first listed
key it contains. Reverse the order to get maxima.

The [half-sampling algorithm](SPAN_BATCH.md#a-tool-for-small-budgets)
avoids b(m) given suitable bounds on all sampled restrictions.
Those bounds can be much larger. For example, take all pairs {z,y}
with one common z. If z comes first there is one jump. Omit z from
the scan and every other key is a jump. This illustrates the parameter
difference, without implying hardness for that example.

### A joint histogram

A zero marginal stays zero after any further additions. Thus a row
can repeatedly take the earliest available key, where availability
means positive marginal over the already chosen list. Skipped keys
never matter, even for future marginals. Availability only shrinks.

Suppose we know caps cᵢ ≥ dᵢ. Give the jth key of row i credit
cᵢ + 1 − j, starting at j = 1. Absent keys get zero. Send the
sum of credits per key over all rows.

**Decoding lemma.** For fixed caps, no two different feasible tables
fitting the caps give the same histogram.

Take one order as true. In each differing row the two lists have
a first differing head, since stopping depends only on the common
prefix. The true head gets strictly more credit in the true row,
even if the competitor picks it later. Every key gaining credit
in the competing row was available at divergence and comes strictly
after the true head in the true order. Choose the earliest true
diverging head over all rows. Its credit loss in the competing
table cannot be compensated anywhere. This proves uniqueness.
Exhaustive search suffices for decoding.

[Lean](../../LinearMatroid/JumpHistogram.lean) proves this lemma as
`LinearMatroid.JumpHistogram.decode` under the first-difference
property, distinctness within each list and the length bounds.
The coding costs and algorithmic reductions below are mathematical
proofs.

### Sending the caps

Drop identically zero rows by evaluating each function on the full
set. If none remain, stop. Otherwise the known row count r is at
most Q. Send

    s = max(1, ⌈Q/m⌉),     hᵢ = ⌊dᵢ/s⌋,     cᵢ = s(hᵢ+1).

Only s and the h vector need transmission. Send s by a self-delimiting
integer code. Since Σ hᵢ ≤ Q/s ≤ m the vector has at most binom(r+m,m)
possibilities. The histogram has mass at most

    Σ dᵢ cᵢ ≤ Q + s Σ dᵢ ≤ (1+s) s m.

It has at most binom(m+(1+s)s m,m) possibilities. Use fixed-width
indices after sending s. By binom(a,m) ≤ (ea/m)^m and r ≤ sm this
is a prefix code of length O(m log₂(2+Q/m)).

### Turning the code into comparisons

The [joint forest theorem](JOINT_FOREST.md#a-single-submodular-problem)
needs a code for the vector of greedy increments of one submodular
function. For each row f put M = f(E) and use

    g(T) = 2^M (1 − 2^(−f(T))).

This is integer-valued and submodular. The marginal at current
value v for a gain a in f is 2^(M−v)(1−2^(−a)). It decreases as
v rises and a falls, strictly if v rises and a stays positive.
Thus the ordered list and the labelled vector of g increments
determine each other. Given the list, simply replay it. Given the
vector, among remaining keys with positive recorded increment,
the next jump is the unique key whose current marginal equals its
recorded increment. Every later jump has at least one intervening
positive increase in v.

Sum the g functions with successive powers of a fixed radix larger
than every g(E). The sum is submodular and each labelled increment
unpacks without carries. Consequently our code describes its entire
increment vector. The joint forest theorem adds O(m b(m)) expected
comparisons to the code length up to constant factors, proving the
claim. The large integers here are structural. There is no RAM
time claim.

## Local comparisons for a menu

Let L ≥ 1 bases on n labels be given, together with any already
proved inequalities P and an m-element sample S. Use cheaper first.
A basis A requires y < x whenever y belongs to A, x does not and
A−y+x is a basis. Discard entries directly contradicted by P.

For each label x, including sampled ones, form two families of subsets
of S. Omit empty sets.

* For each remaining A take the sampled y required below x by A,
  skipping inequalities already in P. Add one common set of sampled
  keys known below x by P. We want maxima in this family.
* Do the same for keys required above x. We want minima here.

Write lₓ and uₓ for the numbers of distinct answers in these two
families on the actual input. Set

    Q(S) = Σₓ (lₓ² + uₓ²).

**Local menu theorem.** For any t > 0 we can leave no two candidates
differing on at least t sampled labels, preserving a listed optimum,
in expected

    O(m [b(m) + log₂(2+Q(S)/m)] + 1 + (n−m) ln(2L)/t)

comparisons on each order.

Run the ordered-jump algorithm twice. At each x learn the clique
on its returned endpoints together with x itself if sampled.
There are O(Q(S)) edges in total, since a clique with no endpoints
costs nothing. Use [batched graph comparisons](BUCKET_GRAPH.md) on
the m sampled labels with fresh randomness. This fits the first term.

For each entry combine its bounds with the common bounds by taking
the larger lower and smaller upper endpoint, using infinite defaults.
Discard empty open intervals and any entry failing a sampled x test.
Every surviving entry now respects all its internal sample exchanges.

The [conflict lemma](../prediction/CHAIN_CONFLICTS.md#two-candidates-give-instructions-for-the-same-label)
counts at least |S ∩ (A △ B)| distinct off-sample labels with
disjoint intervals for each surviving pair A,B. Its proof uses the
true sorted sample only to count witnesses. Adding the common bounds
can only narrow intervals. We can detect every such clash locally.

Among F remaining pairs at sampled distance at least t, some x
therefore has at least tF/(n−m) clashes. If m=n there are no such
pairs. Each clash votes at an upper endpoint z where one entry
requires x < z and the other x > y for y ≥ z. Compare x to the
median vote. If x is cheaper, votes at or above the median lose
their lower-bound entry. Otherwise votes at or below it lose their
upper-bound entry. Discard contradicted entries and repeat. The
pair count falls by a factor at most exp(−t/(2(n−m))) per comparison
from at most L². This proves the bound, including tied votes.

### How far this gets us

As in [sample selection](../prediction/CHAIN_CONFLICTS.md#choosing-the-sample),
choose S structurally to hit every difference of size ≥ 32n ln(2L)/m
in at least t = 16 ln(2L) places. The remaining diameter is then
at most 32n ln(2L)/m. For example, take m = ⌈K n/b(n)⌉ capped at n.
If ln(2L) ≤ C n/b(n) and Q(S) ≤ m polylog(n), the total expected
cost is linear. Taking K ≥ 3072 C gives diameter at most n/96
when uncapped, and the capped case leaves at most one entry.
One may also average the logarithmic cost over good samples.

Thus [prediction and repair](../repair/PREDICT.md) would suffice if we could
prepare such menus containing the optimum in expected linear
comparisons throughout the required minors and duals. This is the
missing hypothesis. Even a small menu can have many different
extrema at many labels. The gain here is that a large number of
different partner sets alone no longer forces us to sort S.

Run `python3 scripts/check_jump_histogram.py` for small exhaustive order
checks with coverage functions and random binary matroid checks
of the local conflict count.

[Shrinking scans](SHRINKING_SCAN.md) extend the bound to arbitrary
history-dependent deletions and allow a different exceptional set
of missing endpoints in each candidate.
