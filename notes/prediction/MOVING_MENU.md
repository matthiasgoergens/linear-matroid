# Let candidates correct themselves during the comparisons

[Fractional probes](FRACTIONAL_PROBES.md) remove the path hypothesis
and retain every centre within the ordinary error radius.

[Fixed probe batches](PROBE_PACKING.md) charge actual errors for two
candidates. The bound weakens for small samples.

[Chain conflicts](CHAIN_CONFLICTS.md) use one sorted sample to eliminate
incorrect guesses for the minimum basis. Here a comparison that refutes
a candidate can **repair it instead**. Each correction changes a fresh
label outside the sample. This gives a deterministic theorem for
approximate guesses without listing their possible corrections.

Fix a strict cheap-first order. Write Δ(A,B) = |A △ B| for Hamming
distance. Call a basis U an improvement of A if every cheap prefix
contains at least as many members of U as members of A, allowing
equality. Let

    D(A) = max Δ(A,U) over improvements U.

Greedy G is an improvement of every basis. The algorithm never needs
to learn D, the prefixes, or the improving paths used to bound D.

**Theorem.** Give L ≥ 1 candidate bases, a budget d ≥ 0 and a sample
size 1 ≤ m ≤ n. With O(n + m log(2m)) deterministic comparisons
return a sublist of the original bases that

* retains every A with D(A) ≤ d and
* has Hamming diameter O((n/m)(d + ln(2L))).

The guarantees hold simultaneously for all orders consistent with
the transcript. An empty sublist is possible if there is no good
candidate. In particular if d + ln L = O(n/log(2n)) and at least one
candidate meets the budget, we can predict G to any fixed positive
error fraction in linear comparisons. Take m a sufficiently large
constant times n/log(2n), use any survivor, and add d for its distance
via the good candidate. Sort directly for bounded small n.
Such menus prepared on every input would suffice for
[exact linear comparisons](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors).

Ordinary expansion to all bases within d costs an extra term of order
d log(en/d) in the logarithmic list size. Here we avoid this term
under a stronger hypothesis on the *directions* of possible corrections.
The fractional method linked above settles the unrestricted radius question.

## Choose the sample before seeing the order

Round d down to an integer. Set h = d + ceil(log₂(2L)).
Designate every pair of original centres at distance at least 32nh/m.
Choose an m-subset S hitting every designated difference in at least
16h places. This is possible by the
[same sampling argument](CHAIN_CONFLICTS.md#choosing-the-sample).
A uniform sample hits such a difference in mean at least 32h, the
lower tail is at most exp(−4h), and there are at most L² pairs.
Search deterministically using only the centres. Sort S.

## Maintain one moving basis per centre

For each original A start U = A. Optimise the labels of S with U fixed
elsewhere. This uses only the sorted order and the unweighted matroid.
It improves every prefix count by greedy on the minor. Mark A dead
if Δ(A,U) > d. Keep doing this after every correction.

An unused outside label x is one on which A and U agree. A comparison
with a sample label can prove an improving exchange between x and a
sample label y at U. In that case we may perform one such exchange,
then optimise S again. Reoptimising never changes an outside label.
We only correct unused outside labels. Thus

1. U always improves A, since each exchange replaces a dearer label
   by a cheaper one, and reoptimisation preserves prefix dominance.
2. The number of changed outside labels is exactly the number of
   corrections. A live centre has made at most d corrections.
3. Removing a centre on overflow cannot kill any A with D(A) ≤ d.

No claim about the correctness of a frozen label is needed. In fact
the proof works with the maximum distance visited along these
permitted paths in place of D, provided the distance to G is also
bounded when using the diameter as a prediction guarantee.

## Still enough conflicts after the moves

Consider a designated live pair A,B with current bases U,V. The
[chain conflict lemma](CHAIN_CONFLICTS.md#two-candidates-give-instructions-for-the-same-label)
applies to U,V because each is optimal on S with its outside fixed.
It gives at least |S ∩ (U △ V)| distinct outside labels with disjoint
allowed slots. For example U requires x after a sampled row y while
V requires x before a sampled outsider z no dearer than y.

Discard conflicts on labels used by either centre. There remain at least

    |S ∩ (A △ B)| − Δ(A,U) − Δ(B,V) ≥ 14h

conflicts. Indeed a changed sample bit can remove one initial sample
difference, and a changed outside bit can spoil one conflict. The
two charges use disjoint parts of the Hamming distance.

Each such conflict votes for one sample position between z and y,
inclusive. A comparison finding x cheaper than that position certifies
the exchange at U with y. Finding x dearer certifies the exchange at
V with z. Neither the position voted for nor the actual comparison
partner has to equal the sample label used in the exchange.

## Spend tickets on corrections

Give a designated live pair with i,j previous corrections at its ends
exactly 2^(2d−i−j) tickets. Dead pairs have none. Let W be total
tickets. While W > 0, some outside label x receives votes of weight
at least 14h W/n, counting a pair's tickets once at that label.
Compare x to the weighted median position. Either reply certifies
a correction for at least half that ticket weight. Correct every
implicated centre once, choosing any proved exchange if there are
several. All votes concern the states before this comparison.

Each affected pair disappears or loses at least half its tickets.
Consequently W drops by at least 14h W/(4n). A previously known
answer can be reused for free. Initially W ≤ L² 2^(2d), so its
logarithm when nonzero is O(h). Positive W is an integer. After
O(n) steps no designated live pair remains. This proves the theorem.

## When does the hypothesis matter?

* Suppose all labels except a set Z have the correct membership at
  A, and Z is a union of direct summands. On a summand the cheap
  prefix test alone could borrow slack from a different summand.
  Instead use the **path** version above. No improving exchange
  can touch a correct summand, and sample reoptimisation splits as
  well. Thus d = |Z| works, without identifying Z or listing the
  mistakes. More generally it suffices that any sequence of improving
  basis exchanges stays in the d-ball. An optimum of a sample minor
  can be reached by improving exchanges, since every nonoptimal
  basis admits one.
* In a uniform matroid suppose A agrees with G outside an interval
  of d labels containing the rank boundary. Any improvement retains
  the earlier labels and exhausts its rank by the end of that interval.
  Thus D(A) ≤ d even though the affected labels were unspecified.

The distinction from plain error is real, even for binary matroids.
Take a basis v,a₁,…,aₘ of a binary vector space, add a parallel copy
u of v and xᵢ = v+aᵢ. Use the order

    u, a₁, x₁, a₂, x₂, …, aₘ, xₘ, v.

Only v must be replaced by u to optimise the starting basis. Yet we
can replace v by xₘ, then aₘ by xₘ₋₁, and so on down to replacing
a₂ by x₁. Each exchange improves. With a₁,…,aⱼ and xⱼ,…,xₘ
present we recover v from aⱼ,xⱼ and hence recover all remaining
unit vectors. Thus all intermediate sets are bases. The last basis
has distance 2m from the start. This even works with S the starting
basis and fresh outside labels. With xⱼ,…,xₘ forced, v is parallel
to aⱼ,…,aₘ in the contraction and a₁,…,aⱼ₋₁ are still independent
of that class. Sample reoptimisation therefore keeps a₁,…,aⱼ.
Even a one-exchange ordinary error does not bound how far these
corrections can travel. The example leaves open whether the median
strategy can be forced down such a path.

## Verification

[Lean](../../LinearMatroid/MovingMenu.lean) proves preservation of
prefix counts for a swap, growth of the used set, the transfer of
the conflict count and ticket decay, complementing the existing
[chain lemmas](../../LinearMatroid/ChainConflicts.lean). The choice
of sample, matroid composition and iteration bound are written proofs.

[Exhaustive test](../../scripts/check_moving_menu.py) explores every
reachable state using any legal fresh outside correction, with every
sample on all 497 labelled matroids through size five. It checks
54,006 transitions and 485,096 pairs of states, including 44,778
with a strictly positive lower bound on unused conflicts.
