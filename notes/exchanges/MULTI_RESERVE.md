# Two marks per timed path

A [live test](TIMED_PATHS.md) has a path through its loss supports.
We can reserve one vertex per path, with all reservations independent.
What if we want both the first step and the endpoint?

* **Keep disjoint marks.** We can serve at least half the tests,
  respecting their individual windows. The fraction is sharp.
* **Keep every test.** We can assign all mark occurrences to
  independent sets. For every k ≥ 0 simultaneously, at most
  e / 2^k of the e tests require more than the first k+1 sets.
  For example, both marks on at least three quarters of the tests
  fit in three independent sets.
* **Keep whole paths disjoint.** We can select vertex-disjoint
  paths respecting the windows whose **union has rank at least e**.
  This statement counts rank, not paths.

All ranks and independence statements about bookings are relative
to the initial prefix. These are existence results for matching
certificates. They do not entail comparison costs for learning
the two orders.

## A reverse scan that may skip tests

Write Tᵢ for the forbidden prefix and xᵢ for each live source.
Thus xᵢ raises rank over Tᵢ, which contains the initial prefix K₀,
and Tᵢ ∪ {xᵢ} lies inside the next prefix. Each internal vertex
has a spanning support strictly earlier in Q. Any path below
follows these supports to an exit.

Work backwards with a set R of bookings, initially empty.

1. If Tᵢ ∪ R spans xᵢ, skip this test.
2. Otherwise follow a path from xᵢ choosing only vertices raising
   rank over Tᵢ ∪ R. There is always a next step at an internal
   vertex, since otherwise all its support would be spanned.
   Strict Q descent forces termination.
3. Book any nonempty subset of this path, adding it to R.

Every retained path avoids the entire closure of its prefix and
all bookings made so far. Even when some paths are skipped, the
final R satisfies

    r(K₀ ∪ R) − r(K₀) ≥ e.

**Proof.** Track the marginal rank of R over the moving prefix.
Shrinking the prefix cannot lower this number. In going backwards
from Tᵢ ∪ {xᵢ} to Tᵢ on a skipped test, the base rank drops one
while the rank with R is unchanged. On a retained test, adding
even the first booking raises the marginal rank by one. Thus each
test contributes at least one, including skips.

Booking every vertex proves the whole-path assertion. If each
booking set has rank at most b over K₀, subadditivity gives at
least e/b retained paths for b positive. In particular book the
first step and endpoint to get the half guarantee. If they coincide,
book just that vertex. A stronger bound counts such a path only once.

For sharpness take the [binary example](TIMED_PATHS.md#why-disjoint-timed-paths-fail).
The first test has paths xad, xbh and xabh, the second only yabh.
Every first-step and endpoint set for x meets {a,h}, the set for y.
So we can retain only one of the two. Direct sums give the same
ratio at arbitrary even sizes, ordering the copies consecutively.

## Every test with a geometric tail

Use the earlier [single reservation](TIMED_PATHS.md) construction.
After seeing the current path, take its two marks. The following
rule chooses one to reserve permanently, and places the other
in a numbered layer. Marks may coincide, in which case count
two occurrences.

Start with empty layers 0,1,2,... . Find the first layer into
which **either** mark can be inserted independently. Insert one
such mark there, breaking ties arbitrarily, and reserve the other.
Both marks raise rank over K₀, so an empty layer always works.
Reservation choices may depend on the history, since the backwards
construction needs only that the selected vertex is on the path.

The reservations form one independent set, and every layer is
independent by construction. Write H(k) for the number placed in
layers numbered at least k. If a test went beyond layer k, then
**even the mark we reserved** was spanned by layer k at that time.
It stays spanned. Those reserved marks are independent. Thus

    H(k+1) ≤ size of layer k = H(k) − H(k+1).

Starting at H(0) = e gives the claimed tail. This proof needs
no bound on the length or number of available paths.

For a set of labels of rank r over K₀, the total number of marks
on it, counted with multiplicity, is at most

    (k+1) r + floor(e / 2^k)       for every k ≥ 0.

In particular it is zero at rank zero and O(r(1+log(e/r))) for
0 < r ≤ e. Unlike an individual congestion bound this controls
all low-rank sets simultaneously. Alternatively, uniformly reserving
one of the two marks with a fresh coin **after** each path is chosen
gives expected load at most 2r for every fixed set. This follows by
conditioning on the path and history, since booked load is half
of total load in conditional expectation for that step.

To exercise the online placement rule by itself, take 2^k distinct
labels in a free matroid, pair them arbitrarily and then pair the
unreserved survivors, continuing to one survivor. The layers have
sizes 2^(k−1),...,2,1. This gives the exact integer tail for
e = 2^k−1. These abstract input pairs need not arise as timed paths.

## Use in a Hall test

Apply this to the [credited scan](SCAN_CREDIT.md) in A with
K₀ = K ∪ N. With the [component order](TIMED_PATHS.md#a-matching-bound-from-internal-conflicts),
the first step lies in the internal witness set H(x) of its source,
while the endpoint lies in S. The two marks must occur on the
**same** admissible path. The component order may differ from P,
so the endpoint need not be later than x in P for that order.

For a bound independent of the live bits, consider all tests in
W ∩ D and their timed paths avoiding T(x) ∪ N. Choose at most one
path per source, requiring disjoint first-step and endpoint sets
between chosen paths. Let b be the maximum rank over K₀ of the union
of those sets. We may additionally require that a path avoids every
booking set of the chosen later tests. Then

    |S| − |N| ≤ 2w + b − (|N| − r_{A/K}(N)).

Indeed the reverse scan produces a feasible selection of rank at
least e. The analogous whole-path packing bound uses vertex-disjoint
paths and the rank of their full union. These tests retain timing
information lost by taking a union graph before applying Menger.
Neither bound is known to force linear loss in the number of exceptions in
general.

## Checks

[MultiReserve.lean](../../LinearMatroid/MultiReserve.lean) proves the
reverse scan and rank charge, the two-mark bound with a specified
vertex and the endpoint, and the whole-path bound.
[ReserveLayers.lean](../../LinearMatroid/ReserveLayers.lean) constructs
the schedule for an arbitrary specified path mark and the endpoint,
and proves the halving inequality and exponential tail. The
application to Hall tests, the randomised variant and the extremal
examples are written arguments.

Run `python3 -B experiments/two_hop.py` for 7,500 rectangle checks
on 2,500 binary refits, `python3 -B experiments/timed_paths.py` for
the two-test obstruction and `python3 -B experiments/multi_reserve.py`
for the 1,023-pair placement example.
