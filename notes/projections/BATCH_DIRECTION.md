# Replay cheaper contractions, reveal dearer ones

[Reusing samples across retries](BATCH_STACK.md) handles recursive approximate children locally and isolates interference from discarded calls.

A losing label can transmit a rare signal into the **next** failed
winner set. This defeats a local version of the [whole-output
information bound](BATCH_REPLAY.md). But for exact trials we can
avoid paying for that signal. We need only the information about
each sampling coin that reaches the test of **that same label**.

## Which information suffices?

Fix the input to a reached trial as in [batch replay](BATCH_REPLAY.md#a-sufficient-condition-for-constant-overhead).
Number it zero locally. Write I_y for the indicator of excluding
outsider y from the current sample and I_{>y} for the coins of
strictly dearer outsiders. Force r ≥ 1 retries. Write A for the
winner failures at trial r that were excluded in trials 1,…,r−1.
Define the following sum of conditional mutual informations in nats,
using MI to avoid confusion with the coins.

    Pᵣ = Σ_y MI(I_y ; 1[y ∈ A] | I_{>y}).

By the chain rule Pᵣ ≤ MI(I ; A). In fact we can omit the conditioning
on I_{>y} for an even weaker sufficient condition. For each y compare
the joint law of its coin and its selection indicator with the product
of their marginals. The exponential argument of [batch memory](BATCH_MEMORY.md#one-older-sampling-decision)
applied to this single bit and summed gives

    E Σ_{y∈A} I_y ≤ (1+δ)(1−q) E|A| + Pᵣ/δ   for 0 < δ ≤ 1.

Indeed conditioning on dearer coins does not change the coin
marginal. Thus the sufficient criterion in batch replay still works
with the sum of P_{k+1} over reached trials in place of Mₖ.

## Exact trials, arbitrary failures

Suppose that each trial uses the exact sample outsider winners as
seeds. Write L_j for the entire failed batch in trial j, including
losers. Let H₂ be binary entropy. Then

    Pᵣ ≤ H₂(q)/(1−q) E|L₀|
          + ln(1/q) Σ_{j=0}^{r−1} (r−j) E|L_j|.                 (1)

In particular **P₁ = O_q(E|L₀|)** without any winner assumption.
The later terms in (1) are under forced retries. They are a real
limitation for the geometric accounting, since late batches could
cost more than early ones.

### Two facts at a price cut

All spans include the existing contraction. Fix an outsider y.

* **An insertion.** Suppose y passes when omitted from the sample.
  Inserting it leaves all failures strictly dearer than y unchanged.
  Indeed the old sample greedy basis consists of the seeds and
  winning rows. Each cheaper row is spanned by winners no dearer
  than itself. So y is spanned by seeds and cheaper winning rows.
  Its fundamental circuit uses only those labels and y. If y enters,
  the displaced basis member is dearer than y, hence an outsider.
  Exchanging along this circuit preserves the span of seeds together
  with the cheaper rows, and therefore also after adding any further
  rows. If y is a loop or does not enter, nothing changes.
* **A contraction.** To test y in a new trial we may move any
  contracted labels strictly cheaper than y back into the sample,
  including losers. For the full greedy test all these labels
  precede y anyway. For the coverage test, greedy after processing
  the cheaper prefix sees the same flat on either side. Hence
  sampled outsider picks from y onwards agree. The picks before y,
  together with all cheaper rows and the remaining contraction,
  span exactly that prefix flat. Thus the coverage verdict agrees
  too. A contracted y itself can be put in the sample when testing
  y since it then necessarily passes.

### Simulating the suffix

Let F be the r future sample tapes, with **all previously contracted
labels from these trials, including L₀, forced present** at each
step. All other coins are genuine. Given L₀, the cost in relative
entropy compared with independent tapes is at most

    ln(1/q) Σ_{j=0}^{r−1} (r−j) E[|L_j| given L₀].

Indeed the contracted set before each tape is determined by L₀ and
the preceding tapes. Its coins are fixed instead of Bernoulli.
The chain rule gives the display. Averaging bounds MI(L₀ ; F)
by the second term in (1).

For each y its selection indicator is a function of F and L₀
restricted to labels dearer than y. Simulate the trials keeping
only these dearer contractions, updating them from the simulated
failures. At each step the missing cheaper contractions are present
in the tape, so the second cut fact reproduces every dearer verdict.
If y itself was contracted, its forced presence also reproduces
its absence from the failed set. For y still active at the end
all the intervening sample coins for y are genuine. This also
reproduces the freshness requirement in A.

### Revealing coins from dearest to cheapest

Bound Pᵣ by replacing each output bit with L₀ restricted to dearer
labels and F, in that order. The first part costs at most

    Σ_y MI(I_y ; L₀ restricted to >y | all other coins)
      ≤ H₂(q) Σ_y Pr(y fails when excluded).

The extra conditioning can only increase this mutual information
because the coins are independent. With other coins fixed the
first cut fact makes the output constant unless y fails when
excluded. The last sum equals E|L₀|/(1−q).

For the second part reveal alternately each coin and that label's
membership in L₀, from dearest to cheapest. The contributions
MI(I_y ; F | I_{>y}, L₀ restricted to >y) are a subset of the
chain rule terms for MI((I,L₀) ; F). This equals MI(L₀ ; F)
since only the contractions reach future trials. This proves (1).

## Why the whole next output can be expensive

Extend the [binary chain](BATCH_REPLAY.md#even-the-winner-coins-can-carry-too-much-information)
with independent unit rows a,f,b. Put y=b, u=a+f, v=u+b and
x=z₁+f. Use r here for the length of the chain, with gᵢ=zᵢ,
hᵢ=zᵢ+zᵢ₊₁ for i<r and hᵣ=zᵣ+e. The price order is

    y, a, u, v, g₁, f, x, e, g₂,…,gᵣ, hᵣ,…,h₁, b, z₁,…,zᵣ.

Use r² parallel copies of each u,v,hᵢ. Other outsider labels
have one copy. Assume first that all copied types are represented
in both samples. In the first trial u wins, v wins if y is absent,
and y always passes. The seeds together with a span f. Hence
sampling x substitutes for sampling g₁ in the chain test. The
batch is {g₁,x} precisely when x and all g are absent and empty
otherwise. In the full problem x loses since g₁ and the prefix
span x. The label u wins and the row f loses.

Contracting this batch makes f free. Then u loses to a and v
wins if y is absent. But v alone cannot cover y before a.
The label y is still a full winner. Thus y belongs to the next
failed winner set precisely when the rare signal occurred and
the next sample misses y. Without contraction y always passes.

Write p=(1−q)^(r+1). The bad representation event has probability
at most η=2(r+2)(1−q)^(r²). Consequently E|L₀| ≤ 2p+O(r³η).
Let Y indicate the rare signal and Z the output bit for y. Under
the joint law Pr(Y=Z=1) ≥ p(1−q)−η, while the product of marginals
gives at most p(p+η). Applying data processing to this one event
gives MI(I ; A) ≥ MI(Y ; Z) = Ω(rp) at fixed q. Indeed binary
relative entropy at probabilities s,t is at least s ln(s/t)−s.
This refutes a constant local ratio for whole outputs, even on
binary matroids. The large signal concerns **different labels**
from the one selected, exactly what (1) avoids paying for.

## Remaining gap

In the actual procedure recursive covers may lack both cut facts.
Even with exact solves (1) pays for intermediate batches under
forced retries. It gives no uniform polynomial bound in r relative
to the actual geometric bill. The counterexample is local and
does not rule out the global criterion.

[Lean](../../LinearMatroid/BatchDirection.lean) checks suffix greedy
picks and the closure substitution given the two spanning
inclusions. The information argument and construction are written
proofs. [Enumeration](../../scripts/check_batch_direction.py)
checks the cut identities and the rare signal on binary examples.
