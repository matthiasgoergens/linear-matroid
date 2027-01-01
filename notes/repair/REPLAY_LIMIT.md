# The exact threshold for two-rate signed ticket accounting

[Forcing confident guesses](POLAR_REPAIR.md) uses separate error bounds for the paid initial forecast and the unpaid training learner.

Write d for the expected fraction of wrong **membership bits**.
An arbitrary mask is allowed. In the comparison model, it suffices
to get any fixed

    d < d* = (5−√13)/8 = 0.17430609056…

in expected O(n) comparisons on every order of every matroid.
The [previous replay proof](TICKET_REPLAY.md) used 0.174.
The gain is small. The point is to identify exactly which information
would be needed to go further. We also prove a converse **for a
specified accounting method**, even allowing distinct ticket rates,
a different pilot rate and slack in each signed estimate.

## Two competing costs

Use the algorithm and notation of [ticket replay](TICKET_REPLAY.md).
The initial guess has k mistakes. A repair iteration at size n pays
for three exact requests of total size P, fixes h mistakes, and leaves
a residual of size m with k−h mistakes. Write V for the final filter
survivors before fixing h mistakes and Z for the paid diagonal, so
m ≤ |V|−h and |Z| ≤ h. Use a potential αn + (β−α)k.

Take a rational r close to (4+√13)/3 and set

    a = 2/(3r),   b = 2/3,   t = a/2,
    β = r+1,      α = βt,    g = r−1.

The pilot has rate a and flagged labels are promoted to rate b.
Both classes have ticket probability t. We have

    (1+α−t)/a−β = g,   (1+α−t)/b−β = −g,   ga = b−a.

Consequently the signed replay estimate, in expectation, is

    P + α|V| − β|Z| ≤ (a+t)n + (b−a) d n + εn.

Here ε can be arbitrarily small at fixed rates. Use the same prior
training, smoothing, truncation, bounded redraw simulation and
minimax as in the earlier proof. To make the overhead small take
each training and cap error and the width of the flag threshold
interval at most τ. The expected number of changed flags over
all single toggles is at most n/(aτ). Skipping replays with more
than 1/(aτ²) changes costs at most τn extra survivors in expectation.
Round the finite game to accuracy τn. Thus the losses are O(τn)
and the comparison constant can depend on τ.

The two margins, multiplied by 3r, are exactly

    3r [α − (a+t) − (b−a)d] = r−2 − 2(r−1)d,
    3r [1 − α − (β−α)d]     = 2r−1 − (r+1)(3r−1)d.

Both vanish at the stated irrational r and d*. For any smaller
fixed d choose a nearby rational r and then a small enough τ to
make both strict. The first pays for repeated repairs with the
inherited mask. Summing gives total expected child volume at most
αn+(β−α)k. The second makes that volume shrink geometrically after
fresh predictions. Every iteration pays for at least its pilot
in expectation, so scanned volume is linear as well. This gives
exact Las Vegas optimisation as in the earlier proof.

For a fully rational example take r=158449/62500 and d=0.174306.
Allow 0.17430601 training error and an extra 10^(−8)n on the bill.
The child volume factor is at most 4999999/5000000. These constants
are for existence.

## What the converse covers

Use fixed prices 0 < α < β with β > 1. Pay the residual potential as
above. Start at pilot rate p, thin low labels to rate a ≤ p, promote
high labels to rate b ≥ p, and preserve at least the pilot's signed
count (high surprises minus low surprises). Inclusion and ticket
rates are conditional on all other raw locations, with own flag fixed.
Tickets require inclusion and may have different positive rates s
for the two classes. The proof can choose an arbitrary g ≥ 0.

For each class bound its expected contribution to
P + α|V| − β|Z| by a constant plus g times sampled surprise probability
on low labels, or minus g times that probability on high labels.
Use only the following per-label upper bill from replay, requiring
the bound to hold for all the local inputs of that estimate.

    i + w + s − sy/i + αj/s − β(y+j−sy/i).

Here i is the inclusion rate a or b, w the potential surprise
probability, y the sampled surprise probability and j the probability
of a ticketed diagonal hit. The estimate permits w=y=0 with j=0 or
s, and w=1,y=i,j=s. We only need those three cases. Allow arbitrary
slack in the two constants.

Finally replace the signed count by its pilot lower bound and require
the resulting bill to fit for **every** flag/surprise table with at
most d expected misclassification fraction. Require the fresh-mask
bound α+(β−α)d < 1. This is a relaxation of the rate equations above.
It does not claim that all adversarial scalar cases occur together
on a matroid. Using other facts about the joint law is one possible
way to beat the threshold.

## The endpoint constraints

Put t = α/β, c = 1+α−t. Write the two class constants as t+A and
t+B. The first two endpoint cases give i+max(s,α−(β−1)s) ≥ i+t.
The last case has bill i+1+α−βi, independent of s. Thus

    A ≥ a,   A ≥ c+a−(β+g)a,
    B ≥ b,   B ≥ c+b−(β−g)b.

Write q=gp. All low with surprise fraction d and all high with
surprise fraction 1−d both have error d. Paying the residual in
these two cases requires

    c−1 ≥ max(A+dq, B−(1−d)q) ≥ (1−d)A+dB.                 (1)

The fresh-mask bound implies βd < 1 and c < 2. If g ≥ β−1,
the maximum in (1) is at least max(q,c−(β−1)p) since b ≥ p.
This is at least c/2, impossible. Hence β−g > 1.

For v > 1 and 0 ≤ w ≤ v−1 the minimum over i of

    max(i,c+i−vi) + wi

is (1+w)c/v, attained at i=c/v. Apply this with v=β+g and
w=dg, using q ≥ ga. Also apply it with w=0 to each class. Put

    r = β−1,    x = β/(β+g),   y = β/(β−g),   M = β(c−1)/c.

We obtain

    M ≥ (1−βd)x+βd,     M ≥ (1−d)x+dy,                       (2)
    (2x−1)(2y−1) = 1,    1/2 < x ≤ y,    M ≤ r.

Since α+(β−α)d < 1, substituting the resulting upper bound on t
in M gives

    M [2r+1−(r+1)²d] < r(r+1)[1−(r+1)d].                    (3)

## No room beyond the root

It suffices to rule out d* ≤ d ≤ 1/2. In particular d ≥ 4/23.
The second bound in (2) implies M ≥ 1/2+√(d(1−d)) ≥ 7/8
by the product constraint. For 7/8 ≤ r ≤ 11/5 this contradicts
(3). Indeed the difference

    7[2r+1−(r+1)²d] − 8r(r+1)[1−(r+1)d]

is increasing in d. At 4/23 its value times 23 is
133+114r−148r²+32r³. With u=11/5−r this is
1027/125 + (1814/25)u + (316/5)u² − 32u³, positive in the range.

For r ≥ 11/5 use the tangent inequality 2y+2r²x ≥ (r+1)²
from the same product constraint. At x ≥ (r+1)/(2r) use the first
bound of (2), increasing in x. Below that point use the second
with the tangent, decreasing since d(1+r²) ≥ 1. The bounds meet at

    2rM ≥ (r+1)(1+(r−1)d).

Together with (3) this would force

    2r²[1−(r+1)d] − [2r+1−(r+1)²d][1+(r−1)d] > 0.

But increasing d makes (2) harder and decreases the upper bound
on M in (3), so it suffices to evaluate at d*. There the left side
factors as

    −d*(2−d*) (r−(4+√13)/3)² (r+1/3).

This proves the ceiling. In particular varying the ticket rates
cannot bypass it without changing what the analysis charges.

[Lean](../../LinearMatroid/ReplayLimit.lean) checks the rational witness,
margin identities, endpoint interpolation and normalised obstruction
(2)–(3) over rationals directly, proving 16d²−20d+3 > 0. The
normalisation, real limiting argument and probabilistic assembly
are written proofs. The Lean argument uses a polynomial identity
instead of evaluating at an irrational number.

[Exact enumeration](../../scripts/check_counterfactual_tickets.py)
also checks the new rational rates on 124,416 weighted outcomes and
663,552 conditional redraws of four-label instances.
