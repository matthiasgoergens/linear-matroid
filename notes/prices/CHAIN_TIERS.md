# The comparison rate can depend on the number of sorted lists

[Sparse trigger orders](SPARSE_CLOCKS.md) allow separate price lists per label and exact optimisation from bounds on small order projections.

Consider exact minimum basis optimisation on **any matroid**. Suppose
the n labels are already in w nonempty sorted lists, with unknown
interleaving. All bounds count additional weight comparisons on each
fixed input, in expectation. Use public tie breaks, free structural
search and binary logarithms. For positive integers s put

    H(s) = 1 + log* s,       L(s) = ceil(H(s) log₂²(2H(s))).

**Known lists.** The cost is O(n L(w)). Thus w may be the width
of any known comparison poset, using a minimum chain partition.
In fact, numbering the lists from longest to shortest, with lengths
nᵢ starting at i = 1, the cost is

    O(Σᵢ nᵢ L(i)).

So k stray labels outside the first w lists cost at most O(k L(n))
extra. Bounded mean L(i) for a uniform label gives linear comparisons.

**Hidden lists.** Give a finite menu of partitions into at most w
ordered lists each. Give the entries positive weights summing to one.
If any correct entry has weight at least 2^(−h), the cost is

    O(n L(w) + h).

Neither the entry nor h is supplied. The solver is always correct,
even off promise. In particular the menu may contain exponentially
many width-w partial orders, using one chain partition for each.
A distribution on inputs can use the law of a hidden partition as
weights and thus pay its entropy in place of h.

The [common-slot reduction](EXPIRY.md) makes these results possible.
Sorting a sample gives a chain. The order within each list gives
brackets on it. We can break the matroid into small ordinary problems
without discovering how all the lists interleave.

## Visible lists

On each list sample every w-th member, numbering from one. Merge
the sampled sublists into one chain. Balanced merges take at most
(n/w) ceil(log₂ w) comparisons. For each label use the slot of the
preceding sample on its list as a lower bound, counting itself if
sampled. Use one less than the slot of the next sample as upper bound.
Use the end slots where these neighbours are absent.

At any slot each list contributes at most w labels. Indeed the slot
fixes how many of its samples we have passed, leaving at most w
possible indices. Hence overlap is at most w², and the exact result
of EXPIRY gives O(n L(w²)) = O(n L(w)).

### Charging only for lists that survive

Group lists by the smallest j ≥ 0 with L(i) ≤ 2^j. Process groups
in increasing j, including empty intermediate levels. In a current
minor, call labels from tiers through j light and the rest heavy.
Solve twice on the light labels, with the heavy set deleted and
contracted respectively. Both solves retain the old sorted lists.
Their number is at most the last list index through j, so the rate
is O(2^j) per light label.

Contract the winners in the contraction answer and delete the
losers in the deletion answer. These decisions are correct by
predecessor inclusion in the greedy test. With light set A and
heavy set B, at most

    rank(A) + rank(B) − rank(A ∪ B) ≤ |B|

light labels survive, by subtracting the answer sizes. Keep these
labels with the heavy set. At the last level all are decided.

If tier j originally had mⱼ labels, the carry into that tier has
size at most Σ_{i≥j} mᵢ. Both solves together cost at most a
constant times 2^j times this tail. Summing the geometric series
in the opposite order gives O(Σⱼ 2^j mⱼ), as claimed. This argument
also permits arbitrary nested public sets of labels with hereditary
rates for their minor solves, without a chain interpretation.

## Hidden lists

Here even the sample merge needs care. Keep a **single population**
of menu entries through the whole [fresh repair](../repair/PREDICT.md)
recursion. Restrict each list to the current labels and reverse
as appropriate for duality. We give weights on a run, not a prior
on the unknown order. Fix one true entry for analysis throughout.
Write l = L(w).

At a nonempty exact call of size m take the orientation of rank
at most m/2. Draw a fresh independent sample at rate 1/w.

### Sort and update

Each entry distributes its current mass over all interleavings of
its sampled sublists uniformly. For sample size s there are at most
w^s possibilities per entry. Sort the sample under the resulting
normalised mixture. If the actual order gets probability q, this
costs O(s + a) comparisons with a = −log₂ q. Keep only the mass
assigned to that order and renormalise to total one. The true
entry's log mass increases by at least a − s log₂ w.

For clarity, insert sampled labels in ID order. At each insertion
use the conditional law of the gap given the previous sorted
suborder. Positive gaps of probability p have an alphabetic code
of length at most ceil(−log₂ p)+2. Take dyadic subintervals inside
the successive probability intervals using their midpoints at
that precision. The code tree uses ordinary comparisons against
the ordered labels. Verify the proposed gap by its two boundaries
to catch any impossible gap. Conditional surprises sum to a. If
the promise fails and a zero-probability gap occurs, fall back
to sorting the original input. This never happens with a true entry.

### Produce small blocks

Each surviving entry now gives brackets just as in the visible
case. In each list omit an unsampled label if the previous 12w
positions all exist and are unsampled, and the label itself is
unsampled. Keep every sample. For the true entry the expected
number z omitted at this call is at most m exp(−12) ≤ m/1024,
conditional on entry to the call. That entry's list order is fixed
before this sample. No posterior assumption is used.

At most 12w+1 retained labels per list have brackets containing
any one slot, including a possible left sample. Thus D ≤ w(12w+1).
Each entry proposes the restriction deleting its omissions. Branch
its mass uniformly over 2^(5m) words giving a basis mask and the
four bits per original label of total degree-code budget in EXPIRY.
Pad with blanks. For the true entry one word describes its actual
restriction optimum and sweep. Its dates are recovered without any
extra comparison.

Run the two forecast rows per label of EXPIRY with b = 4096l
weighted median probes per row. For omitted labels use blank tests.
Each row keeps its original mass and gives every surviving unresolved
record an extra factor 2^b in copies. The total at most doubles
by the [row lemma](CHAIN_PROBE.md#the-row-lemma). Collapse words
back to their parent entries by summing, then renormalise. If the
true word left u unresolved tests, the true entry's log mass has
gained at least bu − 7m in this stage.

Search publicly over offered entries, bases of their restrictions
and bracket-respecting forward dates. Minimise omissions plus the
vertex cover of uncertified crossings. The true witness bounds the
minimum by z+u. Solve the chosen projection blocks exactly with
[FLOOD](../general/FLOOD.md) for O(ml) expected comparisons since L(D) = O(l).
The solver requires no promise about those blocks. Pad the union
to the parent rank arbitrarily. The selected brackets need not be
correct, since the chosen cover is certified from comparisons.
Deletion preserves all true winners still present. Therefore the
number k of missed winners is at most z+u. Feed the prediction to
the usual repair. Only its main recursive calls share the population,
never the independent block solvers.

### Pay once, including across siblings

Take any finite depth truncation of the mathematical call tree,
supplying exact answers at the frontier without charging or changing
the population there. Process calls sequentially. The chosen true
entry starts with log mass at least −h and ends at most zero.
Writing V,A,U,Z for expected sums of m,a,u,z over charged calls,

    A + 4096 l U ≤ h + 8 V,       Z ≤ V/1024.

Indeed the two gains telescope and E[s log₂ w | entry] ≤ m. This
works even if one unlucky call consumes much of the initial h.
No bound on a single child's rate is needed.

The [three child sizes](../repair/PREDICT.md#the-three-sizes) total at most
37m/48 + 19k in conditional expectation. Counting even children
just beyond the truncation only increases the upper bound, so

    48 V ≤ 48 n + 37 V + 912 (Z+U).

Multiply by l and absorb using the first display. This gives
l V ≤ 8 l n + h and A ≤ 72 l n + 10 h.
Total expected comparisons are O(l V + A). Equivalently, run
the truncated algorithm with actual frontier sorts. Its charged
volume bound is uniform in depth and the expected frontier size
tends to zero, since the tree with exact frontier answers is
consistent as depth grows. At fixed n these extra sorts cost at
most O(log(2n)) times that size in expectation. The untruncated
recursion terminates almost surely. For an everywhere terminating implementation, cap the total
charged volume at n² and sort the original input on overflow.
Markov bounds the extra expected cost by O(V) using the limiting
volume bound. Off promise the cap still guarantees termination.

Taking w = n gives the general rate again. This proof needs all
labels covered by a correct menu entry. It does not make a menu
of low width cheap to construct for unrestricted orders.

[Lean](../../LinearMatroid/ChainTiers.lean) verifies stride and carry
bounds, the entire abstract tier bill, population telescoping and
the scaled volume inequalities. The hidden-list sampling,
comparison algorithm and matroid composition are written proofs.

Run `python3 -B scripts/check_chain_tiers.py` for 46,656 small samples
with three choices of gap cutoff, a mixture update example, and
1,000 binary tier scans with 24,718 carry occurrences. These
checks isolate the local operations and do not simulate the full
shared-population repair.
