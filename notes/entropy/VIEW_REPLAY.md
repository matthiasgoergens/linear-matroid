# Optimisation from the shared information of sparse samples

[Replaying whole groups](GROUP_REPLAY.md) gives O(n L(d) + J) for two views with combined coverage at least 3/2, with an absolute constant and L(d) near log* d.

[One hidden sample](THIN_VIEW.md) replaces mutual information between
samples by a contraction bound and handles dependent streams.

[Robust replay](ROBUST_REPLAY.md) was a necessary condition on
hypothetical hard priors. Here is a direct algorithm for **any prior
and any matroid**. We can leave most labels out of all samples at once.

Fix k ≥ 2, d ≥ 1 and 0 < δ ≤ 1. Given the hidden strict weight order
Π on n labels, draw k subsets S_i by any joint law. For each supported
order and each d-set D require

    Σ_i Pr[S_i meets D | Π] ≥ 1 + δ.                         (1)

Write Y_i for the induced order on S_i including its labels, and S
for the tuple of masks. Put

    J = Σ_i H(Y_i | S) − H(Y_1,…,Y_k | S).

**Theorem.** A deterministic comparison tree correct on all orders
has expected cost O_{k,d,δ}(n + J). It can use the order prior but
never sees the masks, their distribution or the sample orders.
Only weight comparisons are charged. We allow exhaustive search.

For two disjoint uniform samples of size floor(pn) with fixed
0 < p ≤ 1/2, take d large enough that (1−p/2)^d ≤ 1/4 and d ≥ 2/p.
Then δ=1/2 works, and J is just conditional mutual information.
The samples need not cover the ground set, any given pair, or even
each individual label with positive probability (up to d−1 labels
can be permanently omitted in the general theorem). The masks can
depend on Π. No independence inside a sample is assumed.

## One visit

At a current minor on s labels start an empty chain and run the
[sequential experiment](PROBE_REPLAY.md#4-generating-fresh-answers)
once, using parameter m ≥ 8 to be fixed. Each label reports its bin
of gaps against the current chain. Isolate each gap of conditional
probability above 2^(−m) and insert the label on such a heavy hit.
Group the remaining gaps in consecutive runs greedily up to mass
2^(−m), including impossible gaps. There are at most 4·2^m+1 bins,
so the report determines the binary search answers and costs ≤ m+5
comparisons. Use the public posterior given all previous operations.
Use arbitrary valid designs on histories of probability zero.

Write q for the final chain size. For analysis only take the actual
local optimum G. Let L count nonpivots with fewer than d exchange
neighbours at G strictly inside their own reported brackets. All other
s−q−L labels are called rich. A rich label gets one hit per view
containing at least one such neighbour. No hit requires the label
itself to be present.

**Public progress.** Put A=4^d and fix a small η>0. We can get
expected child size at most s−f, conditional on the order and
visit history, with an observable f ≥ 0 satisfying

    q + L ≤ 5A f + 7A ηs.                                    (2)

Here and below size means total size of immediate recursive calls.
Use both preparations below, then take the better certified saving.

* [Chain sandwich](CHAIN_SANDWICH.md) gives at least q−ηs actual
  decisions at cost O_η(s). Taking this option contracts and deletes
  just the decided labels.
* Use the [bracket lemma's row search](PROBE_REPLAY.md#1-count-neighbours-inside-a-private-bracket)
  in each polarity with failure budget floor(ηs). To recall the
  argument, for the low-count losers X list at each winner its
  adjacent X lower boundaries in chain order. Skip those strictly
  below that winner. There are at most ds skips in total since
  each such winner is in the loser's bracket. Send G, X and the
  unary skip counts in O_d(s) bits. The first nonskipped boundary
  is the forecast. Chain search over the entire menu certifies it
  except at ηs rows, thereby certifying all nonskipped comparisons
  there. Sentinel and chain equalities are free. The reversed dual
  handles low-count winners. This costs O_{d,η}(s) comparisons.

Consequently in one polarity at least L/2 rows at the true basis
have at most d uncertified exchanges after suspending ≤ ηs outsiders.
Publicly maximise that count over bases, polarities and suspensions.
Count an exchange as uncertified unless the basis member is proved
cheaper. In particular all cheaper unsuspended competitors count.

Run [nominations](../certificates/NOMINATION.md) for rounds 0 through d, adding
nominated outsiders to the initial suspension. If w_i labels were
nominated with h_i suspended, take z=max(0,max_i(w_i−3h_i)).
Each qualifying row nominates itself by round d. Since
h_{i+1} ≤ h_i + w_i we have

    L/2 ≤ w_d ≤ A(3ηs + z).

The best positive round saves z/2 in expectation. Project onto one
row per distinct nominee. Restoring the suspended outsiders leaves
the projected optimum in the core of nominees and suspended labels.
Every projected winner lifts. Solve a fair half sample of the reversed
dual core recursively, filter it against the full dual core, and fix
the certified winners before recursing on the residual original
problem. The sample costs (w_i+h_i)/2 labels in expectation and
at most 2h_i core labels survive filtering in expectation.
Use complementary answers if working in the dual. These steps cost
O_d(s) expected comparisons outside recursive calls.

Take f to be the larger of z/2 and the number certified by sandwich.
If both are zero, allow a single unchanged child. We have q ≤ f+ηs
and L ≤ 6Aηs+4Af. Adding gives (2).

## One information bill for the entire run

Cap total started volume at n ceil(log₂(2n)), checking before each
visit. If the next visit would exceed the cap, abandon the computation
and sort the original input. Let V,F,Q,B be the expected sums of
s,f,q,L respectively over started visits. Thus F ≤ n by telescoping
the expected child savings, counting any pending children as nonnegative.
One can define the full children using the true sample answer even
when the cap interrupts the sample solve. Unstarted children can only
reduce the volume charged. All nonrecursive comparisons other than
the gap experiments cost at most K₀V in expectation with K₀ independent
of m. Include any fresh private tapes in a public tape R independent
of Π and the views. Posterior designs use no future coins.

Let T be the whole comparison transcript before fallback. By the
chain rule each light report contributes at least m bits of surprise,
so H(T | R) ≥ m(V−Q). Write Z for the expected total hits counted
with multiplicity. Condition (1) gives

    Z ≥ (1+δ)(V−Q−B).

Indeed the entire tree of visited minors and rich brackets can be
determined from Π and R without the masks. Select any d witnesses at
each rich label before exposing S. This is why the hypothesis is on
the original order, even for recursive calls on overlapping sets.

For each view separately replay T from Y_i and R. At each visit send
G, its hit mask and the final insertion tree shape. Also send the merge
of the final chain with this view's local suborder, using the sample
copy first on equality. These cost O(s) bits by the
[gap code](COARSE_REPLAY.md#a-code-for-all-cuts-of-a-growing-chain).
Use reversed orders in dual calls. At a hit the decoder chooses the
latest sampled neighbour for a loser or earliest for a winner. That
proxy must lie inside the reported bracket. Its gap relative to the
then current pivots is known from the merge and shape, hence determines
the report. If it is itself an internal pivot, use the gap just
before it, which belongs to the same bin. The shape refers to inorder indices and needs no future
identities. At other labels send the report in m+5 bits. Send all
ordinary comparison answers literally. The decoder can follow every
choice and detect termination, giving

    Σ_i H(T | R,Y_i) ≤ m(kV−Z) + K₁ V.

This is a code for the traversal as a whole. It does not charge an
entropy per new minor. Conditional on R, total correlation of the
views is at most J+kn by revealing the masks. Its decrease upon
learning T is

    (k−1)H(T | R) − Σ_i H(T | R,Y_i) + H(T | R,Y_1,…,Y_k).

Final total correlation is nonnegative. Substitution yields

    m δ V ≤ J+kn + K₁ V + m(k+1)(Q+B).

Use (2), F ≤ n, and take η = δ/(28A(k+1)). Then take m ≥ 4K₁/δ,
increasing it to at least 8. This gives V = O_{k,d,δ}(n+J).
On fallback the visited size is at least the cap minus n, so sorting
costs O(V) in expectation (handle n ≤ 2 directly). All reductions
are exact. Fixing a tape of at most mean cost gives the deterministic
tree, since termination holds simultaneously on the finite input set
outside a null set.

## A separation from full cuts

There are priors for which the two-sample J is bounded while **every**
full cut separating each pair with constant probability conditional
on each input has Ω(n log n) shared bits. This compares information
criteria only. The example also admits [uniform projected priors](PROJECTED_PRIORS.md).

Take a=floor(n/10), M=(2a)!, and a public list of M independently
drawn uniform permutations. Choose a uniform list index for the input.
We can fix a list with both of the following properties.

1. The average entropy deficit of the order on a uniform 2a-subset
   relative to log₂ M is at most 4 bits.
2. For every subset of size t and every order on it the number of
   list entries inducing it is at most 2^(3n) max(1,M/t!).

For the first, the expected collision probability for a fixed subset
is at most 2/M. Shannon entropy dominates negative log collision
probability, so Jensen gives expected deficit at most one. For the
second, use the binomial tail. For threshold u=2^(3n) max(1,M/t!) the chance of u or
more occurrences of a fixed pattern is at most (eM/(u t!))^u
(round up), by counting u-subsets. There are ≤ 2^n n! patterns.
Thus property 2 fails with probability o(1), and Markov on property
1 gives simultaneous existence. For disjoint uniform a-samples,
forgetting the interleaving loses at most log₂ binom(2a,a) bits.
The two marginals have entropy at most log₂(a!) each, so J ≤ 4.

For any full cut C, possibly input dependent, let t be the smaller
side size. The index has conditional entropy at least log₂ M−n on
average. Property 2 means the larger side leaves at most 3n bits
of index uncertainty, while the smaller leaves at most
3n + (log₂ M−log₂(t!))₊. Since the orders are functions of the
index and C, their conditional mutual information is at least

    E min(log₂ M,log₂(t!)) − 7n.

Separating each pair with probability bounded below implies
E[t(n−t)] = Ω(n²), hence t = Ω(n) with constant probability.
This proves the separation even for cuts chosen after seeing the order.

[Lean](../../LinearMatroid/ViewReplay.lean) proves the initial-suspension
recurrence and selected scalar accounting inequalities. The entropy
argument, recursive composition and example are written proofs.
