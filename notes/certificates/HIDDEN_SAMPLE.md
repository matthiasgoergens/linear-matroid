# Sampling hidden short explanations

Here is a sufficient condition for Las Vegas linear comparison complexity.
It extends the sampling idea of [hidden frames](../graphic/HIDDEN_FRAME.md) to
arbitrary fixed support size, a positive fraction of the outsiders and
even a small linear rank loss. All orders are strict, with ties broken
by label.

Suppose on every n-element input we can choose a polarity and a basis B
in expected O(n) comparisons. For constants 0 < α ≤ 1 and integer k ≥ 0 set

    D = k+1,  a = α/(2D·4^k),  j = ceil(24D/a),  p = 1/j².

Assume there exists a quotient N of M of rank loss d, and a set of good
outsiders of expected size at least αn. Require E d ≤ (α/4)p^D n.
For each good x let L(x) be the rows of B cheaper than x. Require

    x ∈ cl_N(L(x) ∪ T_x),   T_x ⊆ B,   |T_x| ≤ k.

Only B and the polarity are needed by the algorithm. Fix the witnesses
before taking the following independent sample.

## How to charge misses

Sample outsiders S and rows R independently at rate p. Say a good x
misses if it is outside the **original** closure of

    (S − {x}) ∪ R ∪ L(x) ∪ T_x.

Charge a miss if x ∈ S and T_x ⊆ R. Its miss event ignores all these
coins. Thus the expected charge count is at least p^D times the expected
miss count, even with overlapping explanations.

Process charged misses in increasing order. Just before x, take all
earlier charged labels and their explanations, plus L(x) and T_x.
Adding x raises M-rank but preserves N-rank. These sets are nested,
including each preceding addition. Since quotient rank defect is
monotone under inclusion, at most d charges fit. Thus expected misses
are at most αn/4. Excluding sampled outsiders too leaves at least αn/2
eligible labels in expectation.

## Retrying a row completion

Start with R₀ = R. In trials i = 0,…,k contract S ∪ Rᵢ and compute
the exact greedy basis Cᵢ on the remaining rows. Add every omitted
row Oᵢ = B − (Rᵢ ∪ Cᵢ) to Rᵢ for the next trial. At most |S| rows
are omitted each time by the rank formula. The omissions are disjoint,
so every eligible x has some trial with T_x disjoint from Oᵢ.

Extend any unweighted basis Iᵢ of S ∪ Rᵢ by Cᵢ. In this basis the
fundamental circuit of x uses only Iᵢ, cheaper members of Cᵢ and T_x
in the successful trial. Indeed the cheaper members span L(x) after
contraction and every target is contracted or retained. In the reversed
dual, x is therefore a row with at most k improving outsiders after
suspending Iᵢ.

Choose a uniform trial. In expectation at least αn/(2D) rows have
this property. Apply [nomination](NOMINATION.md) for D rounds starting
with these suspensions. With h suspended and w distinct nominees take
z = max(0, max(w−3h)). Then h' ≤ 4h+z and the final w is at most
4^k(3|Iᵢ|+z). It counts at least all the successful rows. Since
E|Iᵢ| ≤ Dpn, we have E z ≥ 3an/4.

## Paying for training

For each trial solve the row problem in its reversed dual, rank at
most |S|. Solve a rate 1/j sample recursively, filter, then solve
the survivors recursively. By [sampling](../sampling/SAMPLE_CUT.md) the expected
child mass is at most n/j + 2jpn = 3n/j per trial. All D trials
cost at most an/8 in expected child mass.

The nomination half-sample and lift cost at most n−z/2 in conditional
expected child mass, counting a retry on the unchanged instance for
zero score. Thus total expected child mass is at most (1−a/4)n.
With fresh randomness per call, summing by depth gives linear expected
comparisons and almost sure termination. Equivalently truncate at a
fixed depth with exact fallback, then couple to the untruncated run.
The hypothesis on finding B remains open in general.

[Lean](../../LinearMatroid/HiddenSample.lean) checks the coin identity, local
rank charge, retry counting and budget lemmas. The matroid reduction
above is a paper proof. [Small examples](../../scripts/check_hidden_sample.py) exercise
the sample and retry steps.

[Hidden wires](HIDDEN_WIRES.md) replaces the quotient by simultaneous
rank tests and allows an unknown list size from a fixed finite menu.
