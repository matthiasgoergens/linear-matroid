# A logarithmic charge at each gap

The [gap sweep](GAP_SWEEP.md) can be recovered with expected

    O(n + Σᵢ log₂(1+wᵢ))

comparisons. This improves the earlier logarithm of the mean.
It tolerates a few very wide regions. For example a sorting block
of size Θ(√n) surrounded by loops has only linear cost under this
bound. Taking a block of size Θ(n/log n) still gives linear cost,
even though the mean width is then Θ(n/log² n).

There is also a result about the **ordinary insertion history**
of an arbitrary matroid. Given its final minimum basis G, one can
recover every prefix optimum in expected

    O(n + Σᵢ log₂(1+dᵢ)),       dᵢ = r(Aᵢ) − |G ∩ Aᵢ|,

where Aᵢ contains the first i labels of any layout. In particular
on inputs with bounded average log deficit, finding the final answer
and recovering the whole history differ by at most linear expected
comparison cost. This does not assume a maximum deficit bound.
We still need to find G in the first place.

## Random budgets for checkpoints

Suppose we have n−1 internal checkpoints, each a matroid optimum
with a predicted basis missing kᵢ winners. The two end answers are
known. Suppose knowing two answers l,r lets us fill the interval
in O((r−l) log₂(2+r−l)) comparisons. Use independent caps tᵢ
taking values 1,2,4,… with

    Pr[tᵢ ≥ 2^j] = 2^(−3j)     for j ≥ 0.

We can stop doubling once the cap covers n. Their second moments
are bounded by Σ 2^(−j). Run [capped batch correction](../batches/CAPPED_BATCH.md)
once, in expected O(n) comparisons by Jensen. Fill between consecutive
successful checkpoints. For fixed prices, success events are
independent because only the caps determine them.

**Cost of filling.** Give each unit segment the length L of its
containing interval between successes. The bill is bounded by a
constant times n plus the sum, over dyadic m ≥ 1, of the numbers
of unit segments with L ≥ 4m. Indeed each segment pays for all
but a constant number of the binary digits of L.

Partition checkpoints 1 through n into consecutive bins of m,
discarding a final short bin. A gap between successes of length
L ≥ 4m has L−1 consecutive failed checkpoints. Full bins entirely
inside this run cover at least L−1−2(m−1) ≥ L/2 positions. Hence
charge at most 2m per all-failed full bin.

* If at least half of a bin has kᵢ ≤ m^(1/6), each such checkpoint
  succeeds with probability at least 1/(8√m), by rounding up to a
  power of two. The probability all fail is at most exp(−√m/16).
  All these bins cost O(n) in expectation summed over dyadic m.
* Otherwise distribute 2m among the more than m/2 positions with
  kᵢ > m^(1/6). Each pays at most four at this scale, and qualifies
  at most O(log₂(1+kᵢ)) times across scales.

This proves O(n + Σ log₂(1+kᵢ)). No regularity of the error profile
or knowledge of its values is required. Work outside comparisons
is uncharged.

## Two interpolation rules

For the cross-only sweep use the free rows as the prediction, so
kᵢ = wᵢ. The [nested sets](GAP_SWEEP.md#one-hidden-permutation) give
the filling rule by sorting the difference of the endpoint sets.
In fact **any** forecasts for the individual free bases work, with
the bound using their actual miss counts.

For ordinary prefixes let Hᵢ be the optimum on Aᵢ. Every member of
G ∩ Aᵢ wins there by restriction. Contract those winners in each
request and guess any basis of the remaining rank dᵢ. Thus kᵢ ≤ dᵢ.
This version compares only labels outside G, including when filling.

To interpolate between Hₗ and Hᵣ, discard Aₗ − Hₗ permanently.
Every member of Hᵣ wins as soon as present through this interval.
So sort only

    (Hₗ ∪ (Aᵣ − Aₗ)) − Hᵣ,

of size r(Aₗ) + (r−l) − r(Aᵣ) ≤ r−l. At each intermediate gap
contract the present Hᵣ labels and scan the sorted pool restricted
to the prefix. In particular no final winner is in the pool.
This also works with arbitrary forecasts of Hᵢ without G if the
end answer is available or separately charged.

The [test](../../scripts/check_capped_batch.py) checks both interpolation rules
on small binary and Vámos instances. The cost proof is mathematical.

[Minor update trees](MINOR_WALK.md) extend the logarithmic error
charge to branching schedules mixing contraction, deletion and
release. One solved vertex anywhere in a region suffices.
