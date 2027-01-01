# Constant-error prediction suffices for exact matroid optimisation

[Linear targets](../prediction/LINEAR_TARGETS.md) obtain the required prediction on binary matroids from occasional success on a uniform right-hand side.

[A constant list of masks](../sampling/FILTER_PORTFOLIO.md) suffices for both sampling steps with a small change of rates.

[Joint seeds](../exchanges/JOINT_SEEDS.md) give an exact test for the worst
disagreement of two greedy answers after any comparison transcript.
Lean verifies the hitting set and parallel closure characterisations.

**Update.** [Sharing one sampled minor](SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
relaxes the n/96 condition below to n/24. The original constants
remain useful for reductions that budget extra recursive calls.

**Theorem.** The following are equivalent in the weight comparison model
with free unweighted computation. Expectations are for each fixed input.
Use a strict order, breaking ties consistently.

1. Every matroid admits Las Vegas minimum basis optimisation in expected
   O(n) comparisons, with a uniform constant.
2. On every n-element matroid of rank r ≤ n/2, in expected O(n)
   comparisons one can output **any r labels** B such that the true
   optimum G satisfies

       E |G − B| ≤ n/96.

B can be dependent. The algorithm need give no certificate, identify
no correct label and have zero probability of giving the exact answer.
The error is in membership, so a bound on objective value alone does
not suffice. The forward implication is immediate. The reverse uses
a fresh prediction on each recursive call. This is where it gains over
[repairing a single prediction](REPAIR.md).

## Algorithm

Return immediately on empty input. If necessary dualise and reverse
the order so r ≤ n/2, complementing the result on return. Make the
prediction B. Put X = E − B. All samples use fresh independent coins.

* Sample X at rate 1/16 to get S. Put A = B ∪ S.
* To solve the restriction to A, work in its dual N with reversed order.
  Sample A at rate 1/3 to get T. **Recursively solve** N restricted to T.
  Filter all of A against this answer in N. Call the survivors V.
  **Recursively solve** N restricted to V. Complement in A to obtain
  the optimum F of the original restriction to A.
* Filter X against F in the original matroid. Call the survivors U.
  **Recursively solve** the restriction to B ∪ U and return its answer.

Each filter drops exactly those tested labels spanned by strictly cheaper
members of the supplied solution in the indicated order. Greedy spans
each prefix, so this agrees with testing against the whole sampled ground
set at that threshold. All drops are sound by monotonicity of closure.
The [set maxima implementation](../../THEORY.md#verification-and-sampling) uses
expected O(n) comparisons for both filters together. Notice that the
solve on A is implemented by two smaller calls. There is no additional
recursive call on A.

## The three sizes

Condition on the prediction and let k = |G − B|. The crucial inequalities
are in opposite directions.

* **Outer filter.** Every winner in B still wins on A, so F has at most
  k winners outside B. For each x in X survival ignores its own coin and
  sampled survivors are exactly F − B. Hence E|U| ≤ 16k.
* **Inner filter.** The r−k true winners in B are independent, so
  rank(N) = |A| − rank(A) ≤ |S| + k. Conditional on A, ordinary
  Karger sampling gives E|V| ≤ 3(|S| + k). The term k allows a
  dependent prediction.

Write s = (n−r)/16. Conditional on B, the expected sum of the three
recursive sizes is therefore at most

    (r+s)/3 + 3(s+k) + r + 16k
      = 4r/3 + 5(n−r)/24 + 19k
      ≤ 37n/48 + 19k.

Averaging over the prediction gives **at most 31n/32**. A particular
child may have size n. The proof needs only the conditional mean.

For clarity, define a random recursion tree using the mathematical
optima to determine filter outputs even before executing any children.
This is for analysis only. Generate fresh random choices at each node.
The expected total size at depth j is at most n(31/32)^j by conditioning
on its inputs. Thus the expected sum over all depths is at most 32n.
With probability one there are only finitely many nonempty nodes. On
each finite tree induction shows that actual recursive execution obtains
exactly the optima used to define it. Summing the expected local charges
proves the comparison bound. One can also stop at a fixed depth of
order log log n and sort the frontier, since its expected size then
falls below n/log n.

## What to look for next

The predictor can be particularly simple at low rank. For r ≤ n/96
any r labels work. More generally, for a given distribution on orders
the best fixed prediction chooses the r largest marginal probabilities
of membership. After any transcript the same rule applies conditionally.
This suggests looking for comparisons that make those marginals decisive.
A worst-input guarantee is still required for the theorem above.

[Repair.lean](../../LinearMatroid/Repair.lean) proves both hereditary error
bounds, the biased sampling inequality, correctness of the final
restriction, the three-child arithmetic (`bootstrap`) and finite geometric
summation (`geometric`). The probabilistic recursion argument and
composition with duality and the set maxima algorithm are written proofs.
No predictor meeting the general hypothesis is known from this argument.

[Hidden binary blocks](../lower-bounds/BATCH_BARRIER.md#even-prediction-needs-adaptive-comparisons)
show that no fixed number of batches of linear total expected comparisons
can meet the prediction target, even for two supplied disjoint bases.

[Noisy partial answers](../certificates/NOISY.md) weaken the hypothesis to predictions
on a constant fraction of the labels of two supplied bases, allowing
abstentions and some errors.

[Learning per comparison](../prediction/POSTERIOR.md) further reduces the goal to
any constant rate of posterior movement under uncertain distributions.
