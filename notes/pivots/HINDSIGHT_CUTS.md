# One forecast for cuts chosen in hindsight

Assume linear comparisons fail and use the one-sided
[paid critical prior](../prediction/PAID_DENSITY.md), with game parameter
j tending to infinity, density ρ ≥ 1/2 and optimum G. We can now
remove the boundary-test requirement from the **entropy and structural**
conclusions of [sparse addresses](SPARSE_ADDRESSES.md). We can also
change the matroid and work in many different local orders at once.

Imagine sorting each of many lists, then letting someone draw dividers
anywhere in each sorted list. We can forecast the lists before the
dividers are drawn. To interpret the forecast we need to know which
gaps the dividers fell in. Even an adversary who sees the forecast and
the full input can spoil only a sublinear number of entries on average.

## Statement

Use P=o(jn) expected comparisons to prepare a public direct sum N on
the original labels. Call its summands rows. They need not be connected.
Let R be the preparation transcript including coins. The only accuracy
requirement on N is

    E t = o(n),                 t = |greedy(N) △ G|.

Take any B≥2 with A((jB)⁴)=o(j³), where A is the worst exact comparison
rate through the indicated size. For example B can be a tower of twos
of height j by the [general bound](../general/FUTURE_TREES.md).
The simplest application has N equal to the original matroid and
just one row. Break ties publicly.

* After R, o(n) expected comparisons produce one ordered list of
  bins per row. For **every** partition C into at most B consecutive
  intervals per row in true weight order, relabel the bins monotonically
  with interval numbers. Some such relabelling makes o(n) errors in
  expectation, **even taking the maximum over C inside the expectation**.
  The relabelling costs o(n) bits in total. It can depend on C.
* Form F_C by taking the direct sum of the interval slices in each
  row, contracting earlier intervals. Put a=max(1,ceil(log₂ B)).
  Blank the interval numbers of labels in components of F_C of size
  at most ja. For **any** choice of C, even randomised in hindsight,
  the resulting vector Z has H(Z | R)=o(n) bits. The expected maximum
  number of blanks is o(n).
* Write H(F)=max_X (ρ|X|−r_F(X)). Let v_J(F*) be expected nullity
  in the dual of an independent rate-1/J sample at fixed F. Then

      E max_C H(F_C) = o(n),
      E max_C v_J(F_C*) ≤ (2/3)^(J−1) n + o(n)    for each fixed J≥1.

The maxima can use different partitions. The entropy claim concerns
a single selected vector. The table of answers to all cut queries
could reveal the entire order. Nor can the algorithm guess which cuts
someone secretly chose. For example they could put a single divider
near either end of the list.

## 1. Transfer to a prepared direct sum

Here are the details needed to reuse the proofs. Work throughout in
the original experiment. Use a virtual order concatenating the rows
in public order, preserving all comparisons within rows. Cross-row
tests in this order are free. For a grid with separate boundaries
per row we can instead run the closing argument separately in each
row, adding the costs and errors. Use the local number of cells,
padding by empty positions for coding. In particular the cost of a
date depends only on the number of positions **per row**. The local
boundary ranks required by [whole-cell closing](../general/CELL_CLOSING.md)
are genuine weight ranks within the row. All exchange edges are local.

For any prepared local grid with at most L cells per row, unit boundary
tests, total preparation o(jn) and c=max(1,ceil(log₂ L)) with
A(jc)=o(j³), the following modifications suffice.

1. Each set of distinct winner reports incurs at most t additional
   errors against G. In particular the closing proof for small winners
   in [grid omissions](GRID_OMISSIONS.md) still works with cutoff jc.
   Rows smaller than the cutoff can just be solved. Summing the
   closing allowances gives at most n/j. The partial address code
   still costs O(n) bits. Use fixed row order and masks on the whole
   ground set. Search with the posterior conditional on R and grid
   preparation. This gives omissions D containing z=o(n) expected
   N-winners.
2. Put m=|D|. The restriction of N outside D has rank at least
   ρn−t−z and at most z+t wrong winners. The original auxiliary
   rank obstruction therefore gives E m=o(n). The same substitution
   in [the deletion argument](GRID_OMISSIONS.md#2-deleting-holes-costs-only-once)
   gives excess at least H−m−t after the best contraction, and at most
   z+t errors for both the contraction and the dual filter reports.
   Thus the H and v_J bounds hold for this grid, and the expected
   mass of small components is o(n). This uses no density promise
   on individual rows. Rerunning the search at omission probability
   1/2 costs O(n) after preparation.
3. In [sparse addresses](SPARSE_ADDRESSES.md), repeated nominations
   lose at most Kt in score, K the fixed mistake penalty. The
   description given G and R first sends the symmetric difference
   from greedy(N), costing o(n) entropy. The remaining forest code
   uses the known N. Let T include R, the grid preparation and the
   linear search. For the partial local address vector Y we obtain

       H(Y | R) ≤ H(Y | T) + I(G;T | R) + H(Y | G,R) = o(n).

   Indeed the hole code uses local dates, and I(G;T | R) ≤ I(G;T)
   since T includes R. The information bound applies to the original
   experiment, with no assertion about hardness at each leaf R.
   The posterior predictor now uses o(n) expected comparisons beyond
   grid preparation with o(n) expected mistakes.

## 2. A fine grid independent of all later cuts

Put s=(jB)². Rows of size at most s² have o(n) expected total mass.
Indeed solve each such row separately for o(j³n) expected comparisons.
Reporting all those winners costs at most t errors, so their expected
count is o(n). The complementary rows alone then give an auxiliary
problem missing o(n) expected rank with at most t errors. Apply the
rank obstruction and ρ≥1/2. Assign each small row one bin.

In every larger row of size m sample s labels uniformly without
replacement and sort them. Use singleton samples and intervening gaps,
including end gaps. Preparation costs O(n log(2s)/s)=o(n). Apply
section 1 with L=2s+1, for which jc≤s² for large j. The predicted
fine indices give the promised bins. Denote the true fine grid by D₀.

The expected sum of the **largest B** gap sizes in a row is at most

    m √(2B/(s+1)).

Indeed the sum of squared sizes counts ordered pairs in the same gap.
For a fixed first label, conditional on it being unsampled, a second
label at distance k≥1 contributes with probability
binom(m−1−k,s)/binom(m−1,s), by avoiding k positions. The
sum per direction is at most
binom(m−1,s+1)/binom(m−1,s)=(m−1−s)/(s+1), by summing the exact
avoidance probabilities. This gives at most 2m²/(s+1) overall.
Apply Cauchy–Schwarz and Jensen.

Charge all small rows and the largest B gaps per large row, a
quantity W with E W=o(n). For every C the mass of fine cells split
by C is at most W. Map each nonempty fine cell to the interval of
its first label and extend monotonically across empty cells. This
costs O(B log(2s)) bits per large row by listing the changes, hence
o(n) in total. Use a constant map on small rows. Errors are bounded
by W plus the fine prediction errors. This proves the first claim.

## 3. Rank and entropy after arbitrary cuts

For every test set X,

    r_C(X) ≥ r_common(X) ≥ r_D₀(X) − W,

where common uses the union of both cut sets. Indeed splitting a
cell into left and right contracts the entire left side before
testing the right side, whereas the unsplit test contracts only
the tested left elements. Diminishing returns proves the first
inequality and the loss in any subdivided fine cell is at most its
full marginal rank. All total ranks agree. Apply the display also
to complements, using nullity in the dual equal to total rank
minus complementary rank. Section 1 proves both maximum bounds.

Every fine component outside split cells survives intact or merges
in C. In the fundamental graph of greedy(N) its internal edges are
still equal-interval edges. Hence at most W plus the fine blank
count can be blank in C, since c≥a.

Finally use Y from section 1, **not** the possibly noisy forecast.
Send the relabelling, the coarse blank mask and a hole mask covering
all small rows, split fine cells and fine blanks. These cost o(n)
entropy given R. Outside the holes the coarse numbers are known.
Use the [hole code](SPARSE_ADDRESSES.md#3-remove-the-conditioning)
on N with these known numbers, including numbers at any coarse
blanks outside the holes. A wholly hidden nonblank component costs
at most a bits for its date and contains more than ja holes.
All other costs are linear in the hole count. This proves the
entropy claim without multiplying the error count by log B.

## A public family approximating every slice problem

The forecast gives a public family of size 2^o(n). Take all monotone
relabellings above and use the resulting ordered partitions to form
direct sums of slices of N. **For each C there is a single family
member approximating F_C under every new weight order**, even orders
unrelated to the one used to choose C. More precisely, let h be W
plus the number of fine prediction errors. Simultaneously for every
C there is a member L with

    max_order |greedy(L,order) △ greedy(F_C,order)| ≤ 2h,
    max_X |r_L(X) − r_C(X)| ≤ h.

To prove this, use the relabelling from section 2. Greedy on slices
is greedy on N sorting first by interval, breaking ties by the new
order. The two resulting scans agree on the relative order of all
but at most h labels. Delete those labels. Both scans now give
the same basis on the survivors, containing every surviving winner
from either full scan by diminishing returns. Thus the union of
the two full bases has size at most rank plus h. Since each basis
has full rank, each contains at most h elements absent from the
other. Put X first in the new order to get
the second, since both bases have the same size.

Conversely every public member approximates a true interval partition
by applying its own relabelling to the true fine grid. In this direction
only the fine prediction errors count. Thus even a choice from the
family based on further observations preserves the optimum up to
o(n) expected changes under the original weights, by adding t.
This last assertion concerns accuracy only. Further observations must
still fit the comparison budget to apply the theorem again.

In particular, keep the full predicted fine grid without relabelling.
The same movement proof gives a prepared direct sum meeting the
accuracy hypothesis. Its construction needs no within-bin comparisons.
We can therefore repeat for any fixed number of rounds with new
local forecasts. The error estimates do not yet justify an unbounded
number of rounds. That is the remaining obstacle to using the result
for a linear comparison bound.

[Lean](../../LinearMatroid/HindsightCuts.lean) proves test-rank
monotonicity, the loss bound for arbitrary binary subdivisions and
the one-sided difference bound given the common predecessor sets
and rank counts.
The probability, entropy and paid-prior arguments are written proofs.
