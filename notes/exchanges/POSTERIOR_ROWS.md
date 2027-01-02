# Paying for rows after seeing the prediction

[Private masks](MASKED_ROWS.md) only encode proposed positions. [Deterministic discounting](../prices/FIXED_PROBE.md) gives a simultaneous radius when the record names its signed requests.

[Private spectral tests](PRIVATE_SPECTRAL.md) give a single learner against all pairs of private score lists for a prescribed disagreement rule.

[Dyadic prices](DYADIC_PRICES.md) separate the two criteria. Even unlimited row advice can require superlinear total capacity before preparation, while products succeed with logarithmic contributions.

[A linear advice bound](../lower-bounds/SWITCH_ADVICE.md) applies to both sparse forecasts and fractional prices before preparation.

[Switch prices](../lower-bounds/SWITCH_PRICES.md) shows why the optimum basis alone may not specify either fractional list.

In [row variation](ROW_VARIATION.md) we can bound the damage a row
does once we have a predicted order p. Unfortunately the order we
like before probing may be impossible afterwards. Here is a way to
let **every order choose its own prices**. It also allows many more
rows than any individual answer uses.

## A comparison theorem

Work on a finite set of strict input orders with a common public
partial order. Write G(p) for the optimum basis and
D(p,q) = |G(p) − G(q)|. Only the bound D ≤ n and zero diagonal
matter for the prediction argument. A signed row consists of a
centre and a publicly sorted list. Its tests ask whether the first j
entries precede the centre, using one comparison. We may reverse
both order and list. Yes at j implies yes at every smaller index.

Each input q has a record from a public family of size at most 2^h.
A record forecasts one yes index on each of at most m rows. The
other rows are blank. Every forecast made by q's record is true
on q. We need neither the record nor its support as input.

For each p choose nonnegative d(p) and cᵢ(p) such that for every q

    D(p,q) ≤ d(p) + Σᵢ cᵢ(p) [q's record forecasts a test on i false on p].   (1)

The same prices must work against every q. Fix positive integers k,b.
There is a randomised prediction tree of maximum depth 4bk(h+m)
which, for **each actual input p**, returns a basis H with

    E |H − G(p)| ≤ d(p) + Σᵢ cᵢ(p)/k + n/b.                                (2)

We may minimise the first two terms separately on each input before
applying the theorem. This is a finite linear program per input.
The tree can be computed with free unweighted work. Its construction
can be extremely expensive.

## Which comparison to make

Fix an arbitrary prior on the inputs. At a node keep the conditional
distribution of inputs and, separately, a capital account for each
record, initially one. Discard records with no possible input.
A forecast is active if present and still unconfirmed. Confirm it
when a yes test at least as far along the row has been obtained.

While some row has active posterior mass a > 1/k, probe that row
at a median index j of its active forecasts weighted by posterior
probability. Include ties on both sides when defining the median.
Group the active records into L with index ≤ j and R with index > j.
Let l,r be their total **capital**, before seeing the answer.

* If r ≥ l/2, count a hit on every input in L. On yes, these
  forecasts are confirmed and capital is unchanged. On no, R is
  impossible and we multiply L's capital by 3/2 before discarding
  any impossible members. This costs at most l+r.
* If r < l/2, leave capital unchanged on no apart from discards.
  On yes multiply R by 3/2 and L by 2/3, counting a hit on both.
  The new sum is at most l+r. All inputs forecasting j or higher
  necessarily say yes, so each gets a hit.

Other accounts never increase. Either way the conditional expected
number of hits is at least a/2. Each probe confirms the pivot
forecasts or eliminates them, so the process is finite.

Along the actual path let J be the hits and S those paid for by
confirmation. S ≤ m. The true account w satisfies

    (3/2)^J ≤ w (3/2)^(2S) ≤ 2^h (3/2)^(2m).

Indeed each other hit multiplies it by 3/2 and each confirmation
costs at most a factor 2/3. Thus J ≤ 2h+2m. Summing the conditional
bounds over nodes gives expected cost at most 4k(h+m).

## Why the prices can be private

At a final leaf draw a prediction p independently from the same
posterior as the truth q. Fix p. Any forecast false on p must still
be active for q since all confirmations hold on both inputs.
For each row this event has probability at most 1/k over q.
Equation (1) bounds conditional expected loss by p's own bill.
Now average over p. The two draws have identical marginal laws,
so the expected bill is exactly the expected bill of the true input.

Truncate at the stated depth, outputting any basis on overflow.
Markov's inequality adds at most n/b to expected loss (zero cost
needs no truncation). For every prior we have bounded the expected
loss **minus the actual input's bill** by n/b. Finite minimax
against the pure inputs, using all deterministic trees of this
depth with basis outputs, gives one mixture satisfying (2).
Random leaf choices can equivalently be made before execution.
Rational priors suffice by continuity of the minimum over finite
trees. The forecast scheme itself may even depend on the prior
if the same target bills and budgets work in expectation.

## Two applications

For [private starting ideals](ROW_VARIATION.md), take the record
to be the optimum basis. On each signed row forecast the furthest
test forced by that basis and the public order. A trigger t for
a predicted protected winner x missing from the truth is a strict
predecessor of x in the true answer order. Thus the
comparison t before x is forced and false on the prediction.
The rank variation bound gives (1) with the capacities computed
from p's own witnesses. Use both signs to handle both orientations.
With O(n) rows and O(n) total capacity per order the expected
extra error can be made arbitrarily small compared with n. More
generally only the nonblank count per basis matters. We still
need to construct such covers. With linear expected preparation
and expected misses uniformly below 5n/64 by a linear margin on
all minors, [thinned repair](../repair/THINNED_SQUARE.md) gives
exact expected linear comparisons.

For **single comparisons** e one can dispense with records entirely.
Allow nonnegative weights uₑ(q), vₑ(p) with Σₑ uₑ(q) ≤ m and

    D(p,q) ≤ d(p) + Σₑ uₑ(q) vₑ(p) [p and q disagree on e].                 (3)

Query any unasked comparison with posterior mean uₑ above 1/k.
Charge its actual uₑ to the input. These charges sum to at most
m on every path, giving expected cost at most km. At termination
the asked terms vanish and each remaining mean is at most 1/k.
The same independent draw and minimax proof gives (2) with v for
c and depth ⌈bkm⌉. This permits arbitrary input-specific fractional
lists, even when specifying the lists takes more than linear bits.

For example, on a direct sum of private pairs choose both weights
one on the pairs and zero elsewhere. Every mistake contributes
exactly one term. For a less local example, choose a graph on n
labels with an edge between any disjoint sets of size ⌈ηn⌉ for fixed
0 < η < 1/2. O(n) edges suffice by sampling independent uniform
ordered endpoints and a union bound over at most 3^n disjoint set
pairs (miss probability at most exp(−2η²) per draw). For a uniform
matroid, the two basis differences occur in opposite block orders.
Greedily remove crossing edges and their endpoints until fewer
than ⌈ηn⌉ labels remain on each side. Thus unit weights on the graph
satisfy (3) with d = ηn. These examples already have direct solutions.
The open case is to find cheap overlapping lists for general matroids
or to show where this particular sufficient condition fails.

## Formal scope

[PosteriorRows.lean](../../LinearMatroid/PosteriorRows.lean) proves
the capital split, median mass implication, individual path bound,
tree summation and independent-draw billing inequality for integer
costs and multiset posteriors. The construction of the tree from
records, truncation, minimax and applications are mathematical
arguments here. There is no formal end-to-end optimiser in this note.
