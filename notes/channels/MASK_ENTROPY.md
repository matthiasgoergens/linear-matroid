# Entropy of a nearly tight mask

See the [stronger bound](BATCH_VARIANCE.md) and its [refined mask lemma](SHARP_MASK.md).

Here is the structural lemma behind the [subsorting bound](SUBSORT.md).
Flip one coin per private parallel pair in a direct sum and include
both labels or neither. This mask has linear entropy and every basis
fills it to rank. Yet its uncertainty is harmless for optimisation
because the pairs can be solved separately. A version of this
explanation always works.

Let G be the minimum basis in a random strict order of an m-element
matroid M. Let A be any random subset and p the membership marginals
of G. All entropies are in bits. For sufficiently small z > 0 suppose

    H(A) ≥ zm,       E[r(A) − p(A)] ≤ z¹⁸ m.                    (1)

**Lemma.** Using just M and the law, choose ordinary matroids on
disjoint blocks covering the labels. At least zm/2 labels are in
blocks of size at most ⌈4/z⌉. There is at most one other block.
The union Y of their optima in the actual order satisfies

    E |G △ Y| = O(z⁵ log(1/z)) m.                             (2)

We never observe A. Constants are uniform in m. The two terms in
(1) use only the marginal laws, even if A depends on the order.

## Make every basis nearly tight on average

Put cᵢ = Pr[i ∈ A]. For a fixed basis B,

    E_A[r(A)−|B ∩ A|] = E r(A) − c(B).

Average over an independent copy of G. By (1), the mean score
loss of G relative to max_B c(B) is at most z¹⁸ m.

Bucket c in descending order with a shifted grid of spacing w = z¹³.
Choose an offset for which the expected sum of slacks
r(P)−|G ∩ P| over grid prefixes P is at most z¹⁸ m/w = z⁵ m.
Indeed the integral of prefix slack over score thresholds equals
max_B c(B)−c(G) by greedy. Averaging the sum over offsets divides
this integral by w.

Replace M by the direct sum N of bucket slices, contracting earlier
buckets and restricting to the given one. This changes the answer
by at most 2z⁵ m expected bits. To see this, successively promote
the nested prefixes, smallest first, stably within the remaining
suffix. Each promotion gains precisely the current slack in winners,
since all old winners in the promoted segment survive. All gains
are inside the prefix, so counts on subsequent larger prefixes
cannot decrease. This is the nested case of [additive refinement](../cuts/ZERO_FIRST.md).

Every N-basis is an M-basis with the same bucket counts as a
c-maximising basis obtained by greedy. Its score loss is at most wm.
Since r_N ≤ r_M, for **every** fractional basis u of N,

    E[r_N(A) − u(A)] ≤ (z¹⁸ + w)m =: s.                       (3)

A fractional basis is a mixture of basis indicators. Below all
ranks refer to N.

## Where is the entropy?

Connect labels whose mask bits differ with probability less than
t = z⁷. Take connected components. Across components every pair is
separated with probability at least t. Choose a representative and
a spanning tree per component. The representative bits and the
edge disagreement bits determine A. All edge bits together have
entropy at most m H₂(t) by subadditivity, with H₂ binary entropy.

Order the representatives publicly. Let h_D be the entropy of the
bit for component D conditional on all earlier representative bits.
Call D important if h_D ≥ z|D|/4. Necessarily |D| ≤ 4/z then.
The other components contribute at most zm/4 bits in total. Since
H₂(t) = o(z), the important components carry at least zm/2 bits,
hence cover at least zm/2 labels.

## Forecast just the components whose counts can change

Fix **any two** bases B,C of N. We claim that the total size of
important D with |B ∩ D| ≠ |C ∩ D| is

    O(z⁵ log(1/z)) m.                                         (4)

Let u = (1−a)1_B + a 1_C for a in [0,1]. Focus on the important
components J for which u(D) has distance at least 1/4 from every
integer. Forecast just their representative bits in public order.

By the [block version of the slack graph](../rivals/SLACK_GRAPH.md#prescribed-blocks-instead-of-singletons)
there exist independent random subsets Z_D of the components with
marginals u such that Z = ⋃ Z_D satisfies

    r(E) − E r(Z) ≤ 2s/t.

Indeed route only between components. Each directed edge crosses
the random mask with probability at least t. Both directions
together cost at most twice (3). Use the calibrated synthetic
basis law independently copied per component. Z is independent of A.
We need only existence for an entropy estimate.

Start with Z. When exposing a bit in J, replace Z_D by D on a yes
or the empty set on a no. Maintain the expected rank of the current
set plus u of all components forced empty. Condition on the current
set T in all other components and put

    l = r(T ∪ D) − r(T),       v = E[r(T ∪ Z_D) − r(T)].

The two increases before averaging over T are l−v and u(D)−v.
Since v ≤ min(l,u(D)), they are nonnegative and sum to at least
|l−u(D)| ≥ 1/4. Here l is an integer and Z_D is independent of T.
Forecast the cheaper choice after averaging over T. Each mistake
costs at least 1/8 of increase.

At the end let Y₁,Y₀ be the unions forced full and empty and U
the untouched labels. For any realised A the terminal value is

    E_Z r(Y₁ ∪ (Z ∩ U)) + u(Y₀)
      ≤ r(A) + u(E−A) + |Y₁−A| + |Y₀ ∩ A|.

Charge at most one per extra label outside A. In each queried
component a path from the representative has length at most 4/z.
The two mismatch terms together therefore have expectation at most
4mt/z. No approximation of the untouched components is needed.
Subtract the initial expected rank. The expected mistake count is

    ≤ 8(s + 2s/t + 4mt/z) = O(z⁶)m.                            (5)

The mistake bits determine the representative bits in J by replay.
Pad by zeros to length m. Subadditivity and concavity of binary
entropy give H(bits in J) ≤ O(z⁶ log(1/z))m. Conditioning on fewer
previous bits can only increase entropy, so this bounds ∑_{D∈J} h_D.
By importance, ∑_{D∈J}|D| ≤ O(z⁵ log(1/z))m.

Finally average over uniform a. Whenever the two counts differ,
the fractional part of u(D) is uniform since the difference is a
nonzero integer. Thus such an important D enters J with probability
1/2. This proves (4) without a union bound over bases.

## Turn count stability into local solves

Use one block per important component and lump everything else into
one residual block. For any union R of blocks, complement if necessary
so it excludes the residual block. The connectivity

    r(R)+r(E−R)−r(E) = max_B |B ∩ R| − min_C |C ∩ R|

is bounded by (4), applied to maximising and minimising bases.
Use the [local cut construction](../cuts/LOCAL_CUT.md#local-construction)
on N with this partition. In the primal, the block minima together
miss at most K winners and have at most 2K extras, where K is the
maximum connectivity above. Indeed the two side cores contain
r(E)−k true winners at a locally maximal cut of value k ≤ K, and
the two pools have total size at most r(E)+k. No padding is needed.
Adding the earlier 2z⁵ m error proves (2).

In particular on a [hard sequence](../rivals/HARD_SPLITS.md) every random
mask of expected slack o(m) relative to the true marginals has
entropy o(m). Otherwise let z tend to zero slowly enough for (1)
along a subsequence with entropy density bounded below by η > 0.
Retain only important components of size ≤ 4/η. Larger ones carry
at most ηm/4 bits altogether. This gives o(m) error and positive
coverage in bounded blocks, contradicting the hard sequence property.

## Checks

[Lean](../../LinearMatroid/MaskEntropy.lean) proves the conditional cost
inequality given the two rank bounds and separation, mixing over
contexts, replay from the mistakes, and the mistake bound from the
prefix potentials. [Exact tests](../../scripts/check_mask_entropy.py) exercise
independent block copies of a greedy basis law with two-valued
priorities and its actual marginals. They check the terminal bound
for every mask on 60 small binary and Vámos examples and the
separation bound for sampled mask laws. They do not test the
limiting calibration or the asymptotic entropy argument.
