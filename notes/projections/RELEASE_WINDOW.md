# Two passes can spend nearly the whole sample

[Guessing winning gaps](RELEASE_GAPS.md) learns many competitor directions at once and handles different local deadlines in a common scan.

[One outsider win](ORDERED_RELEASE.md#two-passes-for-one-outsider-win-per-component)
per summand permits an exact one-seed repair. **Two wins can cost
arbitrarily many charges in the second pass**, even with hindsight
choice of seeds. More generally, for the reference basis below,
two uniform scans can give expected best raw score o(m) when the
true losses are only Θ(n/ℓ). This includes choosing the row subset
after seeing the scans and branching at skipped tests.

This concerns the specific score |T|−|H| (even before deducting
skips), with only charges available as seeds, fixed T across passes,
and no initial seeds. It does not bound other certificates, other
references, or orders chosen from the unweighted structure.

## Two wins

Use binary unit rows in price order 1 through 2k. Just before row
i put a suffix of ones starting at i (type A), then the indicator
of odd positions in that suffix (type B). Zero columns can be
omitted. Only the first A and B win. Later copies of each pattern
differ from its first version only on cheaper rows.

Scan all A in decreasing starting position, then all B likewise.
Each A charges in the first pass by its leading coordinate. They
span the entire space, so the second pass can seed only A's.

At the test of B starting at 2j−1, project onto positions 2j−1 and
2j. The demand is (1,0). Cheaper rows project to zero. Earlier
starts among the A's supply at most the constant direction (1,1).
Already scanned B's start further right. Thus some charge or seed
must start in this pair, even if the test itself adds nothing.
The k disjoint pairs force at least k final charges counting seeds.
Seeding just the first A gives at most k+1 charges including the
seed, since each even B duplicates the next odd B or is zero.

## Many directions

Use s successive stages of rows. Assign each stage one of d colours.
Before each stage i offer the following outsiders, with strict
prices even for identical copies.

* Aᵢ is the indicator of stages i through s.
* Bᵢ,c is the indicator of stages i through s of colour c,
  for every colour c.

One copy of each type suffices for now. The reference is all rows.
The first stage's offers span precisely the colour indicators,
including their sum A₁. All later offers are covered by these
and cheaper rows. Thus the loss equals the number of colours used.
For a structure-aware scan, testing stage one first already costs
at most d charges.

Contract any rows outside T. The first scan encounters all A's in
decreasing stage order before B's. One A charges per occupied stage,
spanning all projected stage indicators. No B can charge, even by
a guessed positive on a blank. In the second pass require that
every colour at stage i has been tested before any B of a smaller
stage. A tests may occur anywhere.

Take disjoint windows of consecutive occupied stages. In a window
starting at i project to one retained coordinate per stage there.
By the end of the tests at i the Bᵢ,c demand one independent
direction per colour present. Cheaper rows vanish. A's starting
before the window project to constants. No B starting before the
window is available yet. All starts beyond the window vanish.
Consequently

    colours present ≤ 1 + final charges starting in the window.

Each charge is paid at most once. For distinct colours in windows
of width w the loss is at least w−1 per window. The same reasoning
works for windows fixed on the original sample R before choosing
T ⊆ R. Each omitted row can remove at most one demanded direction.
For a window with all stages distinct use the tests at its original
first stage even if that row was omitted.

## Uniform scans, arbitrary subsets and guessed transitions

Here are explicit parameters to keep the budget and quantifiers
straight. Take s a twelfth power and let d = floor(s^(1/4)), w = floor(s^(1/12)),
L = 2^(3s²). Use N = 2^L direct summands with dL unit rows each,
split equally over the s stages (round the row count down to a multiple of s). In desired scan order list
the 2s groups Aₛ,…,A₁, Bₛ,…,B₁, with all colours in a B group.
For group j numbered from 1 give **each** type 2^(s(2s+1−j))
copies. The outsiders per summand are o(L). Hence ℓ = ceil(log₂(2n))
is asymptotic to L, dN ∼ n/ℓ, and at p = K/ℓ for any fixed K > 0
the mean number of sampled rows per summand is asymptotic to Kd.
Write m = pn.

In each of two marginally uniform scans, with probability 1−o(1)
per summand, every type sees at least s² copies before any type
of the next group appears. For each adjacent pair of types across
groups the probability of failure is at most 2s²/2^s by exposing
the first s² positions of their relative order. Union bound over
O(sd²) pairs and both scans. The same permutation may be reused.
Late repetitions are harmless by persistence.

Allow O(m) skipped probes per path over both passes, with arbitrary
guesses under the usual nonblank rule. At most O(m/s²) summands
can have at least s² skips. In every remaining summand with good
order, each type gets a genuine test in time. Thus the first pass
still spans the stage indicators before any B appears, and the
second pass still meets every window demand. The expected number
of sampled rows in exceptional summands is o(m), even chosen
adaptively. Indeed the expected sum of squared sample sizes is
O(Nd²), and the expected exceptional count is o(N). Apply
Cauchy–Schwarz to their product after taking square roots.

Colour the stages periodically 1,…,d. Group each run of d
successive stages starting at colour 1 into a packet. Discard
summands with a repeated sampled packet. Their probability is
O(d³/s) by counting sampled pairs in the same packet, so again
the expected sample discarded is o(m). Conditional on which packets
are occupied once and all others empty, the colours of those
samples are independent uniform by equal stage sizes. Partition
each such R in order into windows of width w, losing fewer than w
rows per summand. For each full window the expected deficit in
distinct colours is at most w(w−1)/(2d), by counting equal pairs.
Thus the best raw score in either pass, even with arbitrary omissions,
has expectation at most

    o(m) + Nw + m/w + mw/(2d) = o(m).

For the first pass use one charge per occupied retained stage.
All d colours occur, so the original loss is exactly dN. The same
sequence works for every fixed K.

[Lean](../../LinearMatroid/ReleaseWindow.lean) proves the abstract
projected rank bill and addition of disjoint bills. The construction,
scan invariants and asymptotics are written arguments.
[Small checks](../../scripts/check_release_window.py) enumerate
colourings, contractions and seed subsets for exact scans.
