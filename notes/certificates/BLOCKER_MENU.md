# Selecting a plan when every proposed minimum can be wrong

[Fresh tests](MASK_COVER.md#consequence-for-matroid-optimisation)
replace steps 3 and 4 below with a single biased scan followed by
ordinary nominations. No auxiliary matroid solve is needed.

Minimise on n = 2q labels supplied as two bases of size q. A plan
lists distinct targets x and, for each, a set Dₓ containing x whose
complement is a flat. These sets can be fundamental cocircuits at
entirely different bases. Define the cost of a plan by

    ∑ over targets x of |{y in Dₓ : y cheaper than x}|.

**Sufficient condition for expected linear comparisons on arbitrary
matroids.** For absolute constants α > 0, C and B, prepare a nonempty
menu of L plans in expected O(n) comparisons on every such input, with

* at least αn targets per plan,
* ln L ≤ Bn/ceil(log₂ n),
* minimum cost at most Cn.

The menu may be adaptive. No indication of a good plan is needed.
Even if every target of the best plan has a cheaper competitor, the
guarantee applies. For a list of reference bases, take all their
fundamental cocircuits with the respective basis elements as targets.
It suffices that **one basis has O(n) improving exchanges**. This
extends the [single-basis criterion](NOMINATION.md). We have no
general construction of the menu.

For instance on disjoint parallel pairs any fixed basis has at most
q improving exchanges, and can miss all q winners. Even a menu of
exp(O(n/log n)) fixed bases cannot guarantee a centre missing at
most q/4 winners there. Under independent fair pair orientations a
fixed centre has Binomial(q,1/2) errors, so the lower tail is
exponentially small in q and a union bound applies. This separates
the two menu promises even though direct pair comparisons are easy.

The proof uses two samplings. The first can be shared among all
plans but may miss a few keys that spoil many rows. The second,
run only on the chosen plan, handles those keys in one transversal
solve. All constants below can depend on α,C,B.

## 1. Learn a plan with few sampled violations

Let ℓ = ceil(log₂ n), k = ceil(Kn/ℓ), with K a sufficiently large
constant chosen below. Sort k independent uniform draws with
replacement from the ground set. Work with sufficiently large n
throughout, sorting outright at smaller sizes. For each plan and
target take the cheapest sampled member of Dₓ as threshold. Use
positive infinity for an empty sample intersection or an absent
target. A violation means the threshold is cheaper than x. Write v
for the number of violated targets of a plan. A fixed best plan has

    E v_best ≤ Ck

by summing the expected number of sampled cheaper neighbours.

Here is a noisy version of the [threshold scan](../prediction/THRESHOLD_LIST.md).
Start with equal weights and perform n rounds. Save the normalised
weights at the start of each round. Draw x uniformly and order plans
by increasing threshold at x, using only the sorted sample. The
violating plans form an initial segment of mass u. Set τ = k/n.

Test the last threshold of the shortest prefix reaching mass τ.
On success try 2τ, 4τ and so on up to 1, capping the final test
at 1. Stop at the first failure or after testing 1. Halve the weights
in the largest successful prefix **once**. If its mass is r (zero
if none succeeded), then u ≤ 2r + τ. The number of comparisons is
at most 1 + r/τ since the successful dyadic probes before the last
test have distinct positive integer multiples of τ as mass targets.

The total weight drops by a factor 1−r/2. The best plan loses at
most a factor two each time its target test would violate. Comparing
final total weight with that plan alone gives

    E ∑ r ≤ 2(ln L + (ln 2) E v_best).

Here n uniform queries hit each violated target once in expectation
conditional on the sample. Return a random plan from a uniformly
chosen saved distribution. Its expected v equals E ∑ u since each
query was drawn after saving. For K ≥ B this gives

    E v ≤ (5+4C)k = Ak.

The expected number of probes is O(n), as is sorting the draws.
The comparison charge allows exactly tied thresholds. A threshold
equal to x never violates.

## 2. What can survive selection bias?

Fix any sufficiently large integer d ≥ 128A/α. For any fixed η > 0,
by making K large enough the selected plan has probability at least
1/2 of the following property.

> There is a set H of at most ηn keys such that at least αn/2
> targets have fewer than d cheaper neighbours outside H.

A target itself may belong to H. We never have to find H.

To prove this, take any fixed plan failing the property. In its
actual cheaper-neighbour graph greedily pack edges with degree caps
d at targets and b = ceil(d/η) at keys until maximal. There are at
most dn edges, so saturated keys number at most ηn. Every unsaturated
target has fewer than d neighbours outside the saturated keys. Hence
at least αn/2 targets are saturated.

Expose the k draws in sequence. Count saturated targets hit by a
packed edge. Until αn/4 have been hit, the conditional expected number
of fresh hits per draw is at least αd/4, by counting the remaining
edges. Each draw adds at most b. After reaching the stopping count,
use fictitious increments b. For each increment X the chord bound
exp(−X/b) ≤ 1−X/(2b) gives a conditional mean of the exponential
at most exp(−αd/(8b)). Multiplying by successive conditioning gives

    Pr[v < αdk/16] ≤ exp(−αdk/(16b)).

Indeed αdk/16 ≤ αn/4 for large n, so the event implies that the
sum of increments stayed below αdk/16. Choose K so that
αdK/(16b) > B+1. A union bound makes the chance that *any* failing
plan scores below the cutoff at most 1/4 for large n. Markov bounds
the chance of selecting a plan at or above it by 16A/(αd) ≤ 1/8.
This leaves the asserted probability with room to spare.

The order of constants matters. The short-row cutoff d is independent
of η. We can therefore choose η very small in the next step.

## 3. Remove hidden blockers with one solve

Here is a general set-system lemma. Give each row d identical slots.
Sample each row independently at rate a, including all its slots or
none. Let F(S) be the greedy minimum basis of the transversal matroid
of keys matchable into the sampled slots. For **any fixed H**, consider
rows with fewer than d cheaper neighbours outside H. Then

    E # of these rows with at least d cheaper neighbours outside F(S)
        ≤ |H|/a.

No flat or distinct-target assumption is needed for this lemma.

Fix a canonical matching of each answer into its slots. Suppose row i
is counted. The optimum for S−i is contained in F(S). Indeed adding
slots releases contracted private keys, so a previous greedy rank
jump persists, as in [transversal nomination](TRANSVERSAL_NOMINATION.md).
Thus at least d cheaper neighbours are absent even from F(S−i).
Match those d to the new slots alongside the old prefix optimum.
On the prefix strictly cheaper than the target, rank rises by d
from S−i to S+i. The canonical matching for S+i restricted to that
prefix realises the new rank. Removing i's slots leaves a feasible
old matching, so all d slots of i receive cheaper keys, including
at least one member of H.

The last event depends on S+i and ignores i's coin. Its expected
count is 1/a times its expected count among sampled rows. On sampled
rows all charges belong to **one matching**, hence number at most
|H|. This proves the lemma even when the matching reroutes old keys.

## 4. Turn the selected plan into progress

Take a = 1/(2dj²) for a large integer j. There are at most 2q rows
so E|F| ≤ q/j². Choose η ≤ αa/16. In the good event of step 2 use
the hidden H there, and otherwise count no targets. The expected
number g of short targets before step 3 is at least αq/2. At most
αq/8 are lost in expectation to the exceptions of step 3.

Suspend F and run d ordinary rounds of [noisy nominations](NOISY.md#mixed-cocircuits-in-an-arbitrary-matroid).
Each round takes the distinct minima W of all remaining nonempty
rows and suspends them too. If h counts prior ordinary nominations,
choose the round maximising z = |W| − 96h. Each nominee wins after
deleting the suspended labels, since all its cheaper remaining
predecessors belong to a flat avoiding it. Restoring the labels costs
at most h + |F| missed predictions. The actual score is at least
z − 96|F|.

Every surviving short target is either in F or nominated within d
rounds, as each miss consumes a fresh cheaper neighbour. Thus for
the final ordinary count h_d,

    E h_d ≥ (3α/8 − 1/j²)q,       96 h_d ≤ (97^d − 1) z.

The latter follows by iterating h' ≤ 97h + z starting at zero.
Set δ = α/97^d and choose j ≥ 2000/δ. The expected score is at
least δq. Only d rounds of batched set minima are needed.

The transversal solve has expected rank at most q/j² on 2q labels.
One [sampling filter](../sampling/SAMPLE_CUT.md) at rate 1/j uses exact children
of expected total size at most 3q/j. As in the [noisy reduction](NOISY.md)
the expected active size per prediction pass is at most 4n/δ.
Including the repair children the expected size ratio is at most

    233/240 + 12/(jδ) < 1.

Fresh coins and geometric summation give almost sure termination and
expected linear comparisons. The constants are intended for existence.

## Checks

[BlockerMenu.lean](../../LinearMatroid/BlockerMenu.lean) checks the bundle
rank arithmetic, the exact coin charge given pointwise matching
bounds, the packing and drift arithmetic, and the wave recurrence.
The matching interpretation, noisy scan, probability tail and full
recursion are written arguments.
[The scan test](../../scripts/check_menu_scan.py) checks the mass and comparison
inequalities with exact rational arithmetic.
[The bundle test](../../scripts/check_bundle_menu.py) checks every target, sample
and hidden set in small systems. [An alternative test](../../scripts/check_blocker_wave.py)
checks a single-slot approach. If a target survives removing the
sample optimum and the next minima, its enlarged-row assignment is
a cheaper removed key. This would allow repeated transversal solves.
The bundled proof above needs only one.

[Hidden targets](HIDDEN_TARGETS.md) samples targets instead of
competitors. It suffices that a positive fraction of one plan's
targets have bounded cost. Their identities need not be listed.
