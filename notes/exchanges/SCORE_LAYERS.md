# Guess a level for each label and pay for distance moved

[Predicting a chain of greedy answers](FLAG_RADIUS.md) has an exact minimax error computed from ranks. Independent shortest paths fit auxiliary shuffles to desired scores.

A [temporary stable batch](STABLE_CELLS.md) separates two independent
problems. What if we have many guesses and even their sizes are wrong?
We can add the guesses before charging errors. A false inclusion in one
batch can cancel a false exclusion in another.

## A noisy split into any number of layers

Minimise with strict prices. Colour the labels red and blue. A valid
score f assigns an integer from 0 through k to each label. At every
threshold j from 1 through k require that

    Hⱼ = {blue with f ≥ j} ∪ {red with f < j}

is a basis with **no improving exchange between two labels of the same
colour**. No requirement on the two extreme colour classes is needed.
If red is a basis, these are precisely the conditions that the sets
{f ≥ j} are [stable](STABLE_PIVOTS.md) when blues go first, preserving
the internal orders. Indeed at the swapped basis the only possible
improving exchanges touching the swapped labels in that temporary
order are within one colour.

We are given only a guess z with values in the same range. It can be
completely arbitrary. For each i independently, form the following
minor on the labels with z = i.

* Contract all blue labels with z > i and all red labels with z < i.
* Delete the rest outside the layer.

Compute its ordinary optimum, using the true order within the layer.
Let P be the union of these answers, G the true optimum. Put

    D = Σₓ |z(x) − f(x)|.

**Theorem.** For every valid f simultaneously,

    |P △ G| ≤ D + a ≤ 2D,

where a counts moved labels whose true membership disagrees with the
prescription at their **old** layer. At that layer a blue moving up
or a red moving down is contracted, the other two cases deleted.

No feasibility test on z is needed. P need not have the right size.
Even with an arbitrary number of levels we only solve on disjoint sets
of labels. The same error bound holds if we report only some layers,
chosen adaptively, and skip all other solves. In particular we can
test the red and blue answers of every layer using [shared extrema](STABLE_CELLS.md#two-checks-per-cell)
and report just the successes in expected O(n) comparisons.

For red a basis take any number of overlapping temporary stable batches.
The number containing each label is valid. Each threshold is a union
of intersections of those ideals. Hence if we add guesses of their
indicators, D charges only the absolute **net** error at each label.
The guessed batches need not be nested, balanced or individually close.
This groups equal counts together, so it can leave bigger problems
than [full signatures](STABLE_CELLS.md).

## Why incoming labels are free

Fix level i. Let A be the true layer, L the guessed one. First leave
A ∪ L free, prescribing all other labels by their **true** levels
relative to i. In this expanded minor the answer on A is exactly G ∩ A.

To see this, first separate the labels strictly above i with Hᵢ₊₁.
Any improving exchange at this basis stays on one side of the split
since crossing requires the same colour. Thus either side can be
solved separately by [fixing the other to its basis bits](IMPROVING_CUTS.md).
Inside the lower side use Hᵢ to separate A from the labels below i.
The two bases agree off A, so this second reference is available in
the minor, with an induced exchange graph. Omit the first step at
i = k and the second at i = 0. This proves the exact layer formula.

The same splits work in the expanded minor. Both references obey
all the prescriptions already made, so their exchange graphs there
are induced too. The final problem on A is identical. This argument
also handles an empty layer, and with k = 0 the claim is immediate.

## Charging errors

From the expanded minor make two changes.

1. Prescribe each outgoing label in A − L according to its guess.
   The stationary labels in A ∩ L suffer at most one changed bit for
   each outgoing prescription disagreeing with G. First fix the
   outgoing bits as in the expanded optimum, which changes nothing
   elsewhere. Flip the disagreeing prescriptions one at a time.
2. For labels outside A ∪ L change the external prescriptions from
   the true ones to the guessed ones. A change occurs only if the
   label crossed level i strictly. Each costs at most one changed bit
   inside L.

For either step the free ground set stays fixed during flips.
Adding a contraction instead of a deletion only shrinks the free
greedy answer by diminishing returns, and the free rank drops by at
most one. Removal is symmetric. This works through dependent
contractions and infeasible prescriptions.

Sum over i. A label moving h > 0 levels pays for h−1 strict crossings,
at most one wrong bit of its own, and its possible contribution to a.
This gives the claimed bound.

**Sharpness.** Take red vectors b₀,b₁ forming a binary coordinate basis
and two identical blue vectors x₀,x₁ equal to their sum. Use prices
x₀ < x₁ < b₀ < b₁. The zero score is valid for k = 1. Guess level 1
on b₀ and x₁ only. The true answer is x₀,b₀. The upper problem
contracts b₁ and chooses x₁. The lower one contracts x₁ and chooses
b₁. All four bits are wrong with D = 2.

## Trade accuracy for layer size

Choose an integer width w ≥ 1 and a single uniform offset u from 0
through w−1. Replace every score t by floor((t+u)/w). The same rounding
of a valid score is valid, since each new threshold is an old threshold
(use the rounded maximum allowed level). Every unit step straddles a
boundary for exactly one offset. Thus the expected new distance is D/w
and the expected error at most 2D/w. This works with f chosen in
hindsight **before** the offset. The algorithm never needs f.

For example, a sufficient target for [the report game](../prediction/REPORT_GAME.md)
is to generate z and a width, and solve selected rounded layers, at
expected total cost O(n), with

    E[number of labels reported − 64 D/w] ≥ δn

for some absolute δ > 0. We may take D to be the distance to the
nearest valid score for the realised order. If every interval of w
consecutive guessed scores contains at most a constant number of
labels, all layers are cheap by direct sorting. Otherwise the two
single-colour checks above can still settle large layers. Finding
good guesses with sufficient yield in general remains open.

[ScoreLayers.lean](../../LinearMatroid/ScoreLayers.lean) proves the
crossing count and total error accounting given the local stationary
bounds. [SwitchCover.flip](../../LinearMatroid/SwitchCover.lean) gives
the underlying rank comparison and [ShuffleCut.lift](../../LinearMatroid/ShuffleCut.lean)
the two-colour local lifting step. Their assembly here and the rounding
argument are written proofs. [The exhaustive check](../../scripts/check_score_layers.py)
tests every valid two-threshold score, every guess and every shuffle
of the fixed internal orders on binary [I₂ | A] with two blue columns.
