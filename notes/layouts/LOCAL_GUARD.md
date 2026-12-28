# Retain local competitors permanently during thinning

In the [one-batch filter](ANCHOR_FILTER.md) deleting a cheap local
competitor can expose the same external key in many requests. We
can retain a large class of these competitors, including ones that
**lose when first retained**, without scanning them at each level.
The trick is to maintain two bases. One candidate set grows while
the other shrinks.

This gives a pointwise improvement to that filter. It eliminates its
binary example in the primal direction. One extra row shows why the
new sufficient condition still needs work.

## The rule

Work after training in one polarity, on m keys, with basis D and
challengers Y. A block U contracts D outside U and keeps the rows
in U. Levels j start at zero and coarsen, with block sizes at most
16^(t+j). For each y independently choose a retirement time with
probability qⱼ = 2^(−j) of being **strictly** later than j. Denote
these still live challengers by Tⱼ. At retirement take the block W
containing y at that level. Protect y forever if

    every row exchangeable with y at D outside W is cheaper than y.

All tests together cost expected O(m) comparisons. The sets whose
maxima we need are known before the pilot solves. Use one batch
of [set maxima](../../THEORY.md#verification-and-sampling), omitting
empty sets. Include every passing retiree in Pⱼ from then on.

We calculate two answers per block, always including the free rows.

* The **backbone** offers Pⱼ.
* The **pilot** offers Pⱼ ∪ Tⱼ.

The second set decreases even when a retiree passes the test.

**Locality.** A protected y cannot win outside its own block at
this or any later level. There, every row of its fundamental
support is forced or cheaper, so y fails its rank test even if
offered alone against the free rows. Thus all external protected
keys can be omitted together. Moreover, the backbone answers at
one level partition the ordinary optimum on D ∪ Pⱼ. Every local
winner persists when we release all rows, and they are disjoint
by locality and fill the rank in total.

## Computing both answers cheaply

At level zero the backbone is D. Solve all pilots by
[rank dispatch](../batches/LOCAL_CORE_BILL.md), with total rank at most m.
At the end of level j let B be the union of backbone answers,
and let K be all pilot winners that are rows or protected.
Write eⱼ for the total number of external pilot wins. Then

    K ⊆ B,           |B − K| ≤ |Tⱼ| + eⱼ.

Indeed K is internal, survives removing live challengers and has
no repetitions. Only live winners occupy the remaining places.
The internal ones count at most once per key.

Let A = Pⱼ₊₁ − Pⱼ. In each parent do the following.

1. Contract the inherited members of K in that parent as well
   as the usual forced rows. Compute the new backbone from just
   the parent's share of (B − K) ∪ A.
2. Keep the same contractions. Compute the new pilot from the
   remaining new backbone winners in the parent and Tⱼ₊₁.

To justify the contractions, each inherited winner is still
offered in both requests, which release more rows and offer a
subset of the child pilot challengers. To justify the first
restriction, the new whole-ground backbone can use old keys only
from B, since adding challengers preserves old losses. Its local
pieces are exactly its restrictions to the parents. For the second
restriction, adding live challengers again preserves losses.
The resulting bases are exact, including identities.

In both batches the total remaining ranks are |B − K|. The number
of distinct keys needed is at most |B − K| + |Tⱼ| per batch.
The repeated live keys are charged once. Thus the expected bill
conditional on the requests is

    O((1+t+j)² (|Tⱼ| + eⱼ)).

In particular there is no repeated charge for the total size of Pⱼ.

## One final filter

As in the [original algorithm](ANCHOR_FILTER.md), test individual
restoration of every external key in each pilot and report it if
it wins. Use the actual pilot basis before the temporary contractions.
All tests together take expected O(m + output length) comparisons
by [group reporting](../batches/GROUP_REPORT.md). The lists cover the true
external winners by restriction.

For fixed U and external y, the test ignores y's own retirement
time. The other offers depend only on the other times and fixed
prices. If y has retired and passed, it cannot win here by locality.
Consequently the reports hitting Tⱼ are exactly the external pilot
winners. Put

    Vₚ = Σⱼ E eⱼ / qⱼ.

This is the expected total length of the lists, and the whole
algorithm costs expected O((1+t)² (m + Vₚ)) since (1+j)² qⱼ
is bounded and summable. The same sufficient condition as in
[the earlier filter](ANCHOR_FILTER.md) now uses Vₚ instead of V.
Couple the two algorithms with the same times. Each new pilot
offers a superset of the old pilot's keys. Hence **every new
report is an old report**, for each realisation separately.

## A separation and a limit

Recall the example with N = k², k = 16^a. Use independent rows
bᵢ,rᵢ and challengers zᵢ = bᵢ + rᵢ over the binary field. For
each residue c mod k add k copies of x_c = Σ_{i ≡ c} bᵢ. Use
price order z,b,x,r. In the layout use a padded cell of four
positions per triple, then the copies. Level j uses aligned
blocks of 16^j positions. All triples are intact from level one.

For **any** training sample S the projected matroid in the primal
has separate coordinates within each triple prior to offering the
copies. Training never takes a copy since the b rows precede it or
are forced. Every surviving triple challenger passes the test upon
retirement at j ≥ 1. Thus all triple competitors are present in
every pilot. No copy can win, even when individually restored,
since all b rows are contracted or offered before it. No triple
key can win externally on intact blocks. Only level zero pays,
so Vₚ ≤ m, whereas the previous primal bound averaged Ω(N log N)
over the marks.

Now add one independent row d, dearer than all other labels, at
the end of the layout and replace every zᵢ by bᵢ + rᵢ + d.
Keep the copies unchanged. On every union of intact level blocks
the original release range is at most one. In either directed
cross test the copies are still blocked. The only possible
remaining cross support is the single d coordinate for z labels
opposite d, in just one direction. Thus the [range formula](RELEASE_RANGE.md)
gives the claim.

Draw the [shared marks](SHARED_ANCHOR.md) at rates δ/2^j starting
with singletons. With probability at least δ(1−4δ) the singleton
bᵢ is marked and both rᵢ and d are unmarked, by independence of
that singleton and a union bound. In training zᵢ wins. Modulo the
training winners bᵢ now has fundamental support {rᵢ,d}. Since d
is outside its block for every 1 ≤ j ≤ a, bᵢ fails the protection
test on retirement by j. In its own block d is nevertheless
forced. The other triples have distinct residues within the block,
and outside triples vanish after the contractions, just as in
the [original example](ANCHOR_FILTER.md#a-binary-obstruction-at-many-scales).
So whenever bᵢ has retired, the first copy of its residue is light.
These reports are distinct as (block,key) pairs within each level.
Their expected count per level is at least

    N δ(1−4δ) (1−qⱼ).

Thus the new list budget can still be Ω(N log N). This is a
limitation of this particular test. For example a preprocessing
step could discard the copies in this instance by inspecting their
original improving supports. What the example highlights is the
effect of a single distant coordinate on many protection decisions.

[Lean](../../LinearMatroid/LocalGuard.lean) checks the rank test for
external exclusion given a spanning support, inheritance, the
old-basis restriction, coin accounting and size arithmetic. The
algorithmic assembly and asymptotics are written proofs.
[Reference scans](../../scripts/check_local_guard.py) compare both reduced
solves with fresh scans, check list containment and exercise
both binary examples.

[Stopping early](GUARD_HORIZON.md) lets the test ignore distant
coordinates and gives linear primal lists on the extra-row example.
Replicating the obstruction within the last processed regions
shows the remaining limitation.
