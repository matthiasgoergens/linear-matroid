# Finding useful pairs from one cheap set

[Row-specific cuts](ANCHOR_LINKS.md) remove the exceptional set using sampled winners and relative order information among their nominees.

The [group colouring reduction](GROUP_COLOURS.md) can try a linear
list of suggested pairs against **every** remaining pair. Here is
a way to produce that list even if each winner has only one hidden
four-row witness. All matroids are allowed.

Let B be a reference basis of rank q on n labels. Minimise with
strict tie breaking. F(J) is the free optimum after contracting
B − J, keeping all other labels. Write U₄ for the union of F(J)
over releases of at most four rows. These are global winners.

Suppose we know a set P of labels. Call x late if every member of
P precedes x. No order inside P is needed. Define the row rank

    f(T) = r(P ∪ (B − T)) − |B − T|,     T ⊆ B.

For every fixed 0 < η < 1, using only unweighted operations we can
produce O_η(q) pairs of rows and a set S ⊆ B such that

* f(S) ≤ η |S|,
* every inclusion-minimal release of size at most four for a late
  winner either contains a suggested pair or lies entirely in S.

Include the singleton groups in the list too. Let V be the winners
covered by one listed group and any two extra rows. Then

    |(U₄ − V) late| ≤ |S| − f(S) = q − r(P ∪ (B − S)).         (1)

In particular the exception is controlled by a rank we can compute
before paying for any colour solves. A prefix can be obtained by
ordinary selection. P can also be just the cheapest few outsiders.

## Why the links are visible

The function f is the rank of the dual of (M/P) restricted to B,
taking the restriction **before** dualising and retaining contracted
labels as loops. Indeed B spans M, so the dual rank formula gives
exactly the displayed expression. Also f(T) counts members of P in
F(T) when P is a prefix. For a general P it counts the free wins
up through P if we move P to the front.

Suppose J is an inclusion-minimal release winning x and i ∈ J.
In the row matroid of rank f,

    i is spanned by J − i.                                    (2)

To see this, let L be the strict cheaper prefix of x. With
(B − J) ∪ L already present, x adds rank. Forcing i in addition
kills that rank increment by minimality, including when i = x.
So i itself adds rank over (B − J) ∪ L. It still does over the
smaller set (B − J) ∪ P. This says f(J) = f(J − i).

Thus we can test a necessary condition using just P, even though
the witness depends on the entire unknown prefix L.

## Peel rows with few partners

Start with S = B. For a remaining row i consider all subsets of
S − i of size at most three spanning i under f. Call them links.
If some set of at most 3(k−1) partners in S − i meets every link,
list the pairs of i with those partners and remove i. Repeat until
no such row remains. The constant k is specified below.

A row with no links leaves for free. A loop has the empty link and
stays. For a minimal release not contained in the final S, consider
its first removed row. By (2) the other rows then form a link, so
a listed pair lies in that release.

Every missed late winner therefore belongs to F(S), by monotonicity
of free winners. At least f(S) members of F(S) have arrived by the
time all of P has been seen, by the greedy rank test. This proves (1).

## Why the remaining row rank is small

Each surviving row has k disjoint links. Otherwise the union of
a maximal packing would be an allowed partner set. For a loop
we can use k copies of the empty link.

Choose each row of the final S independently with probability
p = η/2 to obtain R. For a given i each link is included with
probability at least p³. The k events are independent. Hence

    Pr[i outside the f-closure of R] ≤ (1−p³)^k.

Choose k = ceil(ln(2/η)/p³). Add to R every row outside its
closure. The result spans S and its expected size is at most
η|S|. No sampling is needed to construct the list.

The same peeling proof works for any fixed release size h ≥ 2,
with h−1 in place of three in both the link size and the exponent.
The cost of testing the leftover h−2 rows is where four matters.

## Unique witnesses with no short alternatives

Take q = 4m coordinate rows over the rationals, partitioned into m
quartets. In each quartet take the three-dimensional subspace of
vectors summing to zero. Let W be their direct sum. Order a basis
P of W first, then a copy of the first coordinate vector of each
quartet, then the reference rows. The outsiders form a second
basis. Girth is two.

Choose the first three columns of P so that every three rows
of their matrix are independent. This is possible because W
projects onto any three coordinates. Each required determinant
is a nonzero polynomial on W³, so their finite product is nonzero
somewhere over the rationals. Complete the triple to a basis of W.

Thus U₃ consists of just three labels. Each later coordinate copy
has exactly one winning release of size at most four, its own
quartet. Any other set of at most four rows either misses that
quartet entirely or projects W onto all its coordinates in that
quartet. Yet f(T) ≥ 3|T|/4 for all T by the direct sum formula.
For η < 3/4 the exceptional set is empty. The algorithm discovers
pairs without being given the partition. The example separates
witness criteria, not the difficulty of solving the instance.

## A computable allowance for missed winners

Let g be the smallest circuit size, or q+1 for a free matroid.
Take P to be the first a outsiders, where ηq < a. Since
f(S) < a and P avoids B, the set P ∪ (B − S) is dependent.
Its rank is at least g−1. Thus, writing X for the outsiders,

    |V| ≥ |U₄ ∩ X| − a − (q−g+1).                              (3)

One can replace g−1 by the minimum rank of a set of nullity at
least a − floor(ηq), or simply keep the measured rank in (1).

Girth alone is a weak benchmark. When g is linear, the first g−1
labels already certify linear progress. The measured rank can be
much larger, even with parallel pairs as above.

**Sufficient condition including row winners.** Fix 0 < δ ≤ 1. Use
p = 2^(−t) with t fixed large enough that (1+2t)p ≤ δ/16 and
take a = floor(pδn/16), η = pδ/32. Suppose on every sufficiently
large two-base input one can pick B in expected O(n) comparisons with

    |U₄| ≥ q − r(P ∪ (B − S)) + δn                            (4)

on every run. Then expected linear comparisons
suffice for arbitrary matroids. This is a conditional reduction.
For instance (4) need not hold for uniform inputs at a given B.
The conclusion also allows a separate cheap certificate procedure
to handle inputs outside the promise.

Here are details of the early rows and the recursive bill.
Handle bounded n directly.
On two-base inputs q = n/2, so ηq < a for large n. Find P and
the set E of rows before the last member of P in linear comparisons.

* If |E| ≤ δn/2, at most a + |E| labels are not late. By (1)
  and (4) we have |V| ≥ δn/4. Use group colouring with error
  parameter δ/8. Expected certified progress is at least λδn/4
  and expected exact call volume is at most half that.
* Otherwise F(E) has at most a outsiders. The rows in E themselves
  fill the free rank by the cut. Sample the reference rows at rate
  p and apply [one extra release](RELEASE_CUBE.md). The expected
  number of certified rows is at least |E| − a/p ≥ 7δn/16.
  The [nested training solve](SHORT_RELEASE.md#paying-the-full-bill)
  costs at most (1+2t)pn in expected exact call volume.

Both branches certify a fixed positive fraction at expected call
volume at most half the expected progress. Apply the ordinary
[two-base recursion](COLOUR_COUNTS.md#closing-the-conditional-recursion).
As elsewhere only comparisons are charged. This gives no general
construction satisfying (4).

[Lean](../../LinearMatroid/LinkPeel.lean) proves the essential-row
rank implication, coverage for a valid removal sequence, the
disjoint link packing step and the final capacity arithmetic.
The dual rank identity, random spanning bound and recursive cost
argument are written proofs. [Checks](../../scripts/check_link_peel.py)
enumerate minimal releases and test three partner budgets at
every outsider cut of 90 inputs over three prime fields.
