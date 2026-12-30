# How much can an old batch tell us about a late winner?

[Independent depth limits](BATCH_CAPS.md) remove the growing loss factor. For arbitrary matroids we can screen menus by O(n/log n) actual outsider wins in expected linear comparisons.

[Replaying a contraction](BATCH_REPLAY.md) isolates the information reaching a future trial and separates it from the information in the full batch.

The [reinsertion argument](BATCH_INSERTION.md) costs extra when a
winner fails late in a sequence of retries. A [binary switch](BATCH_DELAY.md)
can make late winners dominate. The important restriction is that
**the only information passed from one trial to the next is its
failed batch**. We can bound the effect of this information on the
sampling history of the winners selected later.

## Result

Use the reference menu and notation of [batch rebuilding](BATCH_REBUILD.md#result).
Let ℓ = ceil(log₂(2n)), J = ceil(log₂(2ℓ)), t = ceil(log₂(J+1)),
and F = 1 + log₂(t+1). For fixed positive C,D,ε, given at most
exp(Dn/ℓ) reference bases, we can certify a subset of the minimum
basis with expected size at least

    max { |X| : B listed, X ⊆ B, d_B(X) ≤ Cn/(ℓ F) } − εn.

Here d_B(X) counts outsider winners after contracting B−X.
The cost is expected O(n) comparisons for every input, with menu
preparation charged separately. The matroid is arbitrary. This
replaces the previous factor of order log J by order log log J.
The question of preparing a menu with a large maximum remains.

Use the original **whole** failure batches, without compression.
The only algorithmic change is the sampling rate within the batch
recursion. Set

    h = ceil(log_{4/3}(16(t+1)²)),    q = 1/(32h),    w = 1/(1−q).

Thus h = O(F), w ≤ 32/31 and w^h ≤ 32/31 by Bernoulli's inequality.
The common release sample has its own, unchanged rate K/ℓ.

## Which randomness matters?

Fix one genuine plan and its unweighted data and prices. Let d₀ be
its initial outsider winner count. At a trial, on retry retain the
failed batch L, contract it and continue. On stop retain L and the
solution returned by the sampled child. Follow this retained path,
as in [the path accounting](BATCH_INSERTION.md#the-accounting-over-the-entire-recursion).
A call here includes all its retries at the same depth. There are
J nonterminal calls on the path.

Index the trials of each call from zero. Write Bᵢ for the **set**
of current outsider winners in trial i's failed batch, empty if
unreached. Uᵢ consists of those in Bᵢ never sampled into a child
through trial i. In this note all sums over calls refer to the
nonterminal calls on the retained path. The fair retry coin gives

    E Σ_calls Σᵢ |Bᵢ| ≤ 2d₀.                                    (1)

Indeed on retry the count drops by at least |Bᵢ|, on stop it cannot
increase, and the coin is independent of the batch. By reinsertion,

    E seeds ≤ (1+12/q)d₀ + (2/q) E Σ_calls Σᵢ w^i |Uᵢ|.          (2)

For clarity, one parent failure costs at most the child charge
in [the insertion inequality](BATCH_INSERTION.md#inserting-one-label)
summed over labels, with coefficient ((1−q)/q)w = 1/q. The parent
keeps this child with probability 1/2 independently. At the last
nonterminal depth use the crude 6d₀/q per trial for two trials in
expectation. The terminal seeds cost at most d₀.

We prove that the weighted sum in (2) is O(d₀). We do not bound
the ratio to the unweighted bill separately in each call.

## The message left by one trial

Condition on the input to a reached trial. Write V for its active
outsiders, T for its rows and G for the d outsider winners. Let
L be the failed batch, D = L ∩ G, b = |D|. All spans include the
existing contraction. Use natural logarithms for entropy.

    H(L) ≤ t E b + 2^(−t) d + E |L|.                            (3)

First describe D using the distribution proportional to 2^(−t|D|)
on subsets of G. The cross entropy is at most t E b + 2^(−t) d.
For the remaining message both parties know the **true prices**.
This is an entropy bound, with no instructions to compare prices.

Scan outsiders in price order. Membership on G is known. At any
other y, if the earlier passing outsiders and cheaper rows span y,
it must pass. Indeed each earlier passing label is covered by the
trial seeds and rows cheaper than y. Otherwise read one bit saying
whether y failed. This decodes L. There are |L|−b bits for failures.
Every passing label queried wins in greedy on V−L against T. At
most b of these winners are outside G since G−D still win and the
total outsider count cannot increase by restriction. So the code
uses at most |L| bits. Given D it is prefix-free since the decoder
knows when the scan finishes. This proves (3).

Let H* be the expected sum of these conditional entropies over
reached trials. By [the tilted batch estimate](BATCH_REBUILD.md#a-bound-on-the-batch-that-depends-on-its-true-winners)
and (1),

    H* = O((t+1)d₀/q).                                          (4)

Here the expected sum of the d terms is at most 2Jd₀ and J2^(−t) ≤ 1.
The bound accounts for the message generated even on the last
trial of a call. The local procedure never reads any other part of
a discarded trial in a later retry. Public alignment and comparison
learning only simulate this genuine execution.

## One older sampling decision

We use a simple information inequality. Take independent Bernoulli
variables Iₓ of mean p. A discrete message M may depend arbitrarily
on them and on auxiliary randomness. From M choose a set A(M).
For 0 < δ ≤ 1,

    E Σ_{x in A(M)} Iₓ ≤ (1+δ)p E |A(M)| + H(M)/δ.              (5)

For each fixed message value a, the exponential moment of

    δ Σ_{x in A(a)} Iₓ − (exp(δ)−1)p |A(a)|

is at most one by independence. Conditioning on M=a increases
this upper bound to at most 1/Pr(M=a). Take logs, use Jensen and
average, with exp(δ)−1 ≤ δ+δ². Independent side information can
be fixed before this argument.

Let Uᵢ(k) contain the members of Bᵢ excluded from sampling in the
last min(i,k) **previous** trials. They already missed the current
sample since its seeds cover that sample. Define

    Xₖ = E Σ_calls Σᵢ w^min(i,k) |Uᵢ(k)|.

We have X₀ ≤ 2d₀ and X_h ≤ 2w^h d₀. Extend the window from k to
k+1. Only i ≥ k+1 changes. Put j = i−k−1. Condition on reaching
trial j and fix its past. For this calculation force k+1 retries
starting at j, which otherwise occur with probability 2^(−k−1).
Fix also the independent future trial tapes through i. Use coins
indexed by label, including unused coins for removed labels.

In (5) use trial j's sample exclusions as Iₓ, with p = 1−q, and
its failed batch Lⱼ as M. The set A is Uᵢ(k). Given the fixed tapes
and Lⱼ we can reconstruct the residual input after j and run the
intervening trials. No other information about j is needed. Its
entropy conditional on the fixed past is unchanged by fixing the
future tapes. Intersecting A with the exclusions gives Uᵢ(k+1).

Multiply (5) by w^(k+1) and restore the probability of survival.
Since wp = 1, the first term is at most 1+δ times the old charge.
For a fixed k each j pays for just one i in its call. Summing gives

    X_{k+1} ≤ (1+δ) Xₖ + (w/2)^(k+1) H*/δ.                    (6)

For this summation one can first condition on entry to each call.
The entry event and its input are independent of that call's new
tapes. No conditioning on which sample child eventually survives
inside the call is used.

## Summing the influence of the past

Set δₖ = (3/4)^k. Since w/2 ≤ 9/16, (6) gives

    X_{k+1} ≤ (1+δₖ) Xₖ + δₖ H*.

For k ≥ h maintain Xₖ ≤ R − 4δₖ(R+H*) with
R = 2X_h + 8δ_h H*. This holds initially since δ_h ≤ 1/8.
Substitution proves the next step, using 4δ_{k+1} = 3δₖ.
By (4) and the choices of h,q,

    R = O(d₀ + (t+1)h d₀/(t+1)²) = O(d₀).

Every call terminates almost surely. Fatou's lemma now bounds the
weighted sum in (2) by R, since on each finite path the windows
eventually contain all previous trials. Hence E seeds = O(h d₀).

## Comparison budget and transfer

In [the shared schedule](BATCH_REBUILD.md#sharing-the-work), smaller
q only decreases public array sizes, cutoff costs and terminal
sorting costs. The expected discounted hits are O(d₀/q). This time
use the benchmark bound d₀ ≤ d_B(X) ≤ Cn/(ℓ F), so that d₀/q =
O(Cn/ℓ). No hit guarantee is needed on arbitrary wrong guesses.
This is why the comparison cap still preserves the benchmark with
high probability. The expected seed cost is also O(Cn/ℓ).

For the best fixed B,X release T = X intersected with the common
sample. The [validation and amplification argument](BATCH_REBUILD.md#transfer-to-actual-winners)
now applies with those two bounds. In particular the comparison
cost is expected linear on every input. Noncomparison work may be
exponential.

[Lean](../../LinearMatroid/BatchMemory.lean) checks the decoder's
forced pass, geometric decay and the window recurrence envelope.
The entropy, sampling, path accounting and transfer are written
proofs. [Enumeration](../../scripts/check_batch_memory.py) checks
the code length and prefix property on small binary instances.
