# Charge only the demand trapped inside a resource set

[Monotone interpolation](../projections/PILOT_TILT.md#bounded-private-groups-sharing-arbitrary-resources) improves the additive cost from quadratic to linear in the number t of table changes.

[Matroid freedom](PILOT_FREEDOM.md) bounds how many sampled copies can win. On two binary bases with blocks of size at most s contained in individual bases, only O(sn/q) labels can reach the majority threshold.

[When scaling leaves ranks unchanged](PILOT_RIGIDITY.md), every majority test with q ≥ 3 rejects every label. Some binary matroids force this for all exact block presentations even with linear-size blocks, in both orientations.

Suppose m cheap labels and m dear ones all qualify for the same
m unit seats. Fixing one seat per winner and then giving q requests
to each sampled winner costs Θ(m) expected absolute seat imbalance
for q ≥ 2. Allow reassignment. Now the entire imbalance is

    |q times the number of sampled winners − m|,

of expectation at most √((q−1)m). These are bounds on the error
of a pilot solution. They can differ even for the **same** pilot.
The first calculation uses an integral assignment. A carefully
chosen fractional assignment can also do well in this example.

Here is a replacement for the [fixed demand bound](FACE_REPAIR.md).
It permits arbitrary local submodular tables and has no preliminary
assignment, even a fractional one. It also yields a sufficient
condition for linear comparisons using the sensitivity of a
maximising set to the independent sampling coins.

## A deterministic inequality

Use the [same model and domain restriction](FACE_REPAIR.md#model-and-result).
Write X_B for X ∩ B. On a fixed order let G be the true greedy
winners, and let z_X be the greatest minimiser at each prefix X.
These form a chain from empty (prepend it if needed) to full.
Define the nondecreasing supermodular function

    D_B(z) = |G_B| − F_B(G_B,z).

It is the largest shortfall |Y ∩ G_B| − F_B(Y,z) over Y ⊆ B.
Delete nonwinners and add missing winners, using the zero or one
visible increments. Hence

    Σ D_B(z) ≤ g(z)

by feasibility of G. In particular every D_B vanishes at empty
since F_B(∅,z) = 0 and its visible increments are at most one.
At each prefix X the rank formula at z_X forces equality in the
sum and in every individual shortfall bound at X_B. For eligibility
D_B counts winners whose entire eligibility is contained in z,
minus any private capacity that can be used, floored at zero for
a private quota. For a private matroid use the nullity of those
trapped winners.

For arbitrary nonnegative integer multipliers a_B let the pilot
use the same g and replace each F_B by a_B F_B. Put

    H(z) = g(z) − Σ a_B D_B(z),
    Z = Σ_{T,U} max_{T ⊆ z ⊆ U} (H(T) − H(z)),

summing over consecutive chain members. The total absolute error
of the pilot greedy increments against the scaled winner bits is

    e ≤ 2Z + H(full).                                         (1)

This is at least as sharp as the bound obtained by first fixing
*any* feasible modular support u_B from the previous argument.
Indeed D_B ≤ u_B with equality on the chain, so each maximum here
can only decrease. In the opening example take singleton blocks.
The chain jumps directly from empty to full, and every proper
subset traps zero winners. Formula (1) gives exactly the displayed
imbalance bound.

### Proof by a signed modular correction

For a layer T,U on coordinates U − T write h(A) = H(T ∪ A) − H(T).
This is normalised integer submodular, possibly negative. Take a
nonnegative modular w large enough that h+w is nonnegative (a
large constant per coordinate suffices). Apply [base repair](FACE_REPAIR.md#the-deterministic-error-bound)
to capacity h+w and demand w. The resulting modular base minus w
is a signed modular lower bound p for h with full equality and

    ‖p‖₁ ≤ h(U − T) − 2 min h.

The proof of repair only uses normalisation, nonnegativity and
submodularity of the capacity. Alternatively choose w large enough
to make it monotone as well.

Concatenate the signed vectors. Diminishing returns gives p ≤ H
on every set, with equality on the chain. The displayed norms
sum to the right side of (1). Subtract p from the pilot objective.
At any prefix X its corrected value before minimisation is at least

    Σ a_B |G_B ∩ X| + H(z) − p(z),

with equality at z_X. Thus the corrected projected increments are
exactly the desired scaled bits. Removing the correction costs at
most ‖p‖₁ by [projected variation](PROJECTED_VARIATION.md#1-a-contraction-theorem).
This also proves minimum norm among all modular corrections
supporting H tightly on this chain, since on a layer minimiser
a lower support must drop by at least −min h.

## Which coin can change the overload?

Take a_B = q with probability 1/q and zero otherwise, independently
for each block. Write m for the number of blocks, s for the maximum
size. Then E H(full) = 0. Within each layer choose the greatest
maximiser of H(T) − H(z). Denote the tuple of maximisers by A.
These choices are for analysis only.

**Monotonicity.** Turning on a block can only enlarge A, coordinate
by coordinate. Indeed let f be the old supermodular objective to
maximise on one interval and d the added nondecreasing function.
For the old and new greatest maxima X,Y, supermodularity and
optimality at X give f(X ∪ Y) ≥ f(Y). Adding d preserves this
inequality, hence X ∪ Y ⊆ Y by greatestness.

Write R_B(A) = Σ_{T,U} (D_B(A_{T,U}) − D_B(T)), between zero and s
by telescoping. Feasibility and tightness at each T imply

    Z ≤ Σ_B (a_B − 1) R_B(A).                                 (2)

There is no absolute value here. A block unresponsive to its own
coin contributes zero in expectation. In fact if A⁺ and A⁻ denote
the two choices with only this coin varied,

    E[(a_B − 1) R_B(A) | other coins]
      = (1−1/q) (R_B(A⁺) − R_B(A⁻)).                          (3)

In particular we get a criterion without counting all possible
maximisers. Suppose a common nondecreasing integer potential J on
the sample cube increases strictly on each coin flip from absent
to present where that block's R_B increases. Its range can be
taken to be the largest number of such sensitive steps on a path
from empty to full, by taking longest path distances to each state.
Using (3) also for J and then Cauchy–Schwarz yields

    E e ≤ 2 E Z ≤ 2s E[J Σ_B (a_B − 1)]
                ≤ 2s √(Var(J) m(q−1)).                       (4)

One can use different potentials on disjoint groups of blocks,
summing the last bound with the respective group sizes. Each
potential may depend on all coins but must obey the indicated
monotonicity and detection conditions on its group's flips.

### A public bound and exact comparisons

Let t be the largest number of strict changes of the vector
(F_B(Y,z))_{B,Y⊆B} along any increasing chain of hidden sets.
Then the potential above has range at most t. Indeed along a path
each layer maximiser moves monotonically inside its interval. At
each sensitive step at least one layer changes the table for the
flipped block at G_B. Concatenate the layer walks in layer order,
inserting endpoints. This witnesses at least as many vector changes
on one hidden chain. Restrictions and fixing visible inputs can
only remove tests. In particular the [minor construction](FACE_REPAIR.md#minors-and-cost)
keeps the same bound, including with contracted dummies.

With v live labels, m ≤ v. The [forced threshold](PILOT_THRESHOLD.md)
gives at most 2 E e expected mistakes. For integer d ≥ 8 take

    q = min(P, 1 + floor(v / (4s² t² d⁴))),

using Var(J) ≤ t²/4. If t = 0 blocks are independent. Otherwise
this gives at most v/d² expected mistakes. With the same definitions
of L and P and the same repair recursion as in the threshold note,
exact expected comparison cost on each order is

    O_s(n + t² P d⁴ 4^⌈log_{d/4} L⌉).

The written argument allows the same substitution of any uniform
bound on twice the standard deviation for t if available on every
minor at the chosen q. The guarantee concerns weight comparisons
alone. For eligibility sets the previous capacity argument applied
to their union can give better bounds. The point of (3) is to
enable analysis of changing demands on general local tables.

### What would suffice in general?

Use q=P evaluated locally. With a correct bounded-block presentation
obtained in expected linear comparisons, (1)–(3) give expected
Hamming error at most four times the sum of expected own-coin
increases in (3), including its factor 1−1/q. Making this sum at
most 0.04v on each problem suffices by [ticket replay](../repair/TICKET_REPLAY.md).
This is a sufficient condition, not a universal construction.
For the naive presentation g = matroid rank and one dedicated
coordinate per label, each sampled winner forces q units onto a
single unit of capacity. The overload can still be linear.

[Lean](../../LinearMatroid/ForcedDemand.lean) checks the signed
correction on one layer, greatest-maximiser monotonicity and the
conditional potential comparison. The assembly and probabilistic
cost analysis are written proofs. The [checker](../../scripts/check_face_repair.py)
compares both error bounds, checks nested maximisers for all single
coin changes and verifies the covariance estimate before applying
Cauchy–Schwarz on small random private quota instances.
