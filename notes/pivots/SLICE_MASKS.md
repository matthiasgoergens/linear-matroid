# Independent tests inside an approximate split

[Hindsight slack](HINDSIGHT_SLACK.md) bounds the expected sum of worst prefix slacks, with one cut chosen in hindsight per block.

[Deterministic multiselection](PREFIX_MENU.md) turns short prefix
lists into exact smaller problems. With 2^d options per cut the
worst comparison rate is within constant factors of 1 + the
general rate on at most d labels.

Suppose arbitrary matroids do **not** admit expected linear comparison
optimisation. Take the record priors of [hard splits](../rivals/HARD_SPLITS.md),
with n labels, strict order and minimum basis G. After O(n) expected
comparisons let the transcript T specify a partition into blocks D
and any matroid N_D on each. Assume just that the union Y of their
actual optima satisfies E|Y △ G| = o(n). The preparation need only
name these problems.

**Local prefix codes.** Given T we can assign each block a separate
binary prefix code for its subsets. In the real order let L_D be
the largest code length of **any** prefix of that block, including
empty and full. Then

    E Σ_D L_D = o(n).                                          (1)

The lengths may be maximised after seeing the whole input, separately
in every block. Each decoder needs only T, its block identity and its
own word. For example one block may use the labels preceding a key
in another block, another may stop where its rank reaches a specified
value, and a third may use the most surprising cut in hindsight.
No comparisons to find these stopping points are assumed.

The stronger requirement compared with small joint entropy is worth
spelling out. A single random bit copied to m blocks has one bit of
joint entropy and m bits of separate entropy. Even blocks of growing
size can make this distinction linear by repeating a shared random
string of their own length.

## A general test for progress

Write N for the direct sum of the N_D. At transcript t put

    p_t(x) = Pr(x ∈ Y | T=t),
    f_D(S) = r_{N_D}(S) − Σ_{x ∈ S} p_t(x).

Allow arbitrary laws for subsets A_D of the blocks, depending on t.
The only relevant inputs are their marginal laws. Then

    E Σ_D f_D(A_D) = o(n)   implies   E_T Σ_D H(A_D | T=t) = o(n).   (2)

Here the conditional entropies are evaluated at the realised t.
Each slack is nonnegative because p_t on D is a mixture of bases.

**Proof.** Independently resample each mask from its marginal given
t and independently of the actual keys. Their union has entropy
exactly the sum on the right. Expected slack against the independent
optimum of N is exactly the sum on the left, by additivity.

If the entropy conclusion fails, on a subsequence a fixed positive
fraction of histories have entropy ≥ cn for some fixed c > 0.
Apply the [sharp mask lemma](../channels/SHARP_MASK.md) on N with its order
prior conditional on each such t. It partitions a fixed positive
fraction of the labels into bounded-size problems and gives one
residual problem, with conditional expected bit error at most a
constant depending on c times the conditional slack. On other
histories keep N. These are structural choices using the prior.
The new split differs from G by o(n) bits in expectation by the
triangle inequality. But a random label now has positive probability
of lying in a bounded-size problem, contradicting the growing-block
conclusion of hard splits. This proves (2).

### Where to get masks

* **Cheap experiments.** Spend another O(n) expected comparisons and
  return any masks such that
  E Σ_D (r_{N_D}(A_D) − |Y ∩ A_D|) = o(n). Then (2) applies.
  Indeed the new transcript moves the conditional G marginals by
  o(n) in expected total absolute value by hard splits and
  Cauchy–Schwarz. At either transcript the expected total difference
  of G and Y marginals is at most E|G △ Y|. Thus replacing the new
  Y marginals by the old ones costs o(n), even after masking.
* **Ordered slices.** If the blocks are successive restrictions after
  contracting previous blocks in M, then r_N(A) ≤ r_M(A) for every
  A. In each slice the rank increment of its part of A after the
  entire past is at most that after just the past part of A.
  Sum and telescope. Hence any random mask with o(n) expected slack
  in M against an independent conditional draw of G gives the same
  bound in N, paying at most E|G △ Y| extra. In particular (2)
  controls the sum of entropies of all its traces on the slices,
  even if all come from the same draw.

## Compare two hidden sequences with one charge for changed winners

Suppose the blocks are ordered slices as above. Let P_i be the
union through slice i, P_0 empty. Take any increasing sequence of
sets X_i and in block D_i test X_i ∩ D_i. This asks whether the
second sequence has already admitted each label by the time the
first one admits it. Both sequences can have ties. The X_i may
be random given T. Only their law is used.

Fix t and write p for the conditional **G** marginals. Put
f(S) = r_M(S) − p(S). If the expected sum of f over the distinct
X_i is o(n), then

    E_T Σ_i H(X_i ∩ D_i | T=t) = o(n).

There is no bound on the number of slices. In particular we pay
for changing G to Y once, even if every label appears in a great
many of the tests.

**Proof.** Diminishing returns gives

    r_{N_i}(X_i ∩ D_i) − p(X_i ∩ D_i)
       ≤ f(P_i ∩ X_i) − f(P_{i−1} ∩ X_i).

On summing, consecutive occurrences of the same X cancel. When X
changes to a larger set Z at boundary P, the uncancelled term is

    f(P ∩ X) − f(P ∩ Z) ≤ f(X).

Indeed apply submodularity to P ∩ Z and X, and drop the nonnegative
union term. The final term is f of the last mask. This proves the
claim after replacing p by the conditional Y marginals on the
disjoint traces, at expected total cost at most E|G △ Y|, and
applying (2). The intermediate terms on the left can be negative,
so dropping unwanted terms before telescoping would be unsafe.

## One codebook for every choice of local prefixes

Fix an integer K ≥ 2. By linear selection find in each block the
prefixes of sizes floor(j |D| / K), 0 ≤ j ≤ K. This costs O_K(n).
Each grid prefix is tight at Y in its block. For each fixed j the
cheap experiment above gives total conditional marginal entropy o(n).
Consequently the sum over blocks of the entropies of their local
grid vectors is o(n), by subadditivity and fixed K.

Given t, encode each block's vector by a Shannon code for its own
conditional law. Reserve an escape for zero-probability vectors.
The expected total length is o(n), since the expected number of
blocks is o(n) by the growing-block conclusion of hard splits
(first bound it by n/b plus the number of labels in blocks smaller
than b, then send b to infinity).

To specify a prefix, append its grid index in fixed width and a
bit for each label of the next grid interval in public label order.
Use the last interval for a full prefix. This adds at most

    ceil(log₂ K) + ceil(|D|/K)

bits in the block. The length bound holds for every prefix of the
real order with the same grid description. To make this literally
a code on subsets, choose the shortest representation of each subset,
breaking ties publicly. Every string in the original prefix-free
format decodes uniquely, so the chosen subset of strings remains
prefix-free. Any subset admits a representation by choosing an
order in which it is a prefix. Thus the expected sum of maxima is
at most n/K + o_K(n). Minimise the expected sum over codes or take
a diagonal sequence of slowly growing K. This proves (1).

### Consequence for further splitting

Even an observer selecting an arbitrary local prefix in every block
cannot produce linear total marginal entropy. More strongly, in
expectation over histories and keys, the Cartesian product of the
lists of local subsets with lengths at most the respective realised
maxima has log size o(n), by Kraft's inequality. The maxima themselves
are hidden. The theorem gives a necessary condition for a hard
sequence, **not** a comparison algorithm for locating those subsets.
For one block a sorted public order has only n+1 prefixes. Conversely
many possible orders can share one short description per cut. Adding
the cost over an unbounded number of successive cuts is still a gap.

[Lean](../../LinearMatroid/SliceMasks.lean) checks rank telescoping from
diminishing returns, the one-mask transfer inequality, the nested switch and its
telescoping invariant given the slice increments, finite
resampling of additive costs and the marginal replacement inequality.
The record argument, Shannon coding and asymptotics are written proofs.
