# What reaches the later trial?

[Replaying cheaper contractions](BATCH_DIRECTION.md) handles losers in two exact trials and separates information about a selected label from the whole output.

[Batch memory](BATCH_MEMORY.md) bounds the information in an entire
failed batch. We can instead charge only information that reaches
a particular future set, averaging over the intervening randomness.
A binary chain separates the two questions. A replay argument works
for exact sample solves with winner contractions. The general
recursive case with arbitrary contractions is open here.

## A sufficient condition for constant overhead

Fix q = 1/32, w = 1/(1−q). Use the retained path and the windows
Uᵢ(k) of [the previous proof](BATCH_MEMORY.md#one-older-sampling-decision).
At each reached trial j fix the whole input and past, and force
k+1 retries. Let I be the vector of current sample exclusions and
A = U_{j+k+1}(k). Keep all later sample tapes **random**.
Write mⱼ(k) for the mutual information between I and A in this
experiment, in nats. Define

    Mₖ = E Σ_calls Σ_reached j mⱼ(k),     S = E seeds returned.

The experiment is for analysis only. Only reaching j is required
in the outer sum. The actual run need not reach j+k+1.

**Criterion.** For fixed constants C,a ≥ 0 it suffices to show

    Mₖ ≤ C(k+1)^a (S+d₀)                                       (1)

uniformly in depth for the benchmark plans. Then S = O(d₀), where
d₀ is the initial outsider count. In particular the menu theorem
allows d_B(X) ≤ C' n/ℓ for any fixed C', with no growing factor
beyond ℓ. Preparing the menu is still a separate question.

To see this, compare the joint law of I,A to the product of their
marginals. Under the product law the exponential moment of

    Z = δ Σ_{y in A} I_y − (exp(δ)−1)(1−q)|A|

is at most one. Under the joint law E Z ≤ mⱼ(k), by Jensen
applied to exp(Z) times the product-to-joint likelihood ratio on
the joint support. Thus in the window recurrence we have

    X_{k+1} ≤ (1+δₖ) Xₖ + δₖ Mₖ,         δₖ = (3/4)^k.

Indeed the factor multiplying Mₖ is at most (w/2)^(k+1)/δₖ ≤ δₖ,
as before. The sets I,A can have arbitrary internal dependencies
under the joint law except that the marginal of I is product.

Start at any fixed h with X_h ≤ 2w^h d₀. All partial products of
1+δₖ are bounded by exp(4). By iteration and Fatou the weighted
fresh bill is at most

    exp(4) [2w^h d₀ + C(S+d₀) Σ_{k≥h} δₖ(k+1)^a].

Choose h so large that the coefficient of S here times 2/q is
at most 1/2. The [reinsertion bound](BATCH_MEMORY.md#which-randomness-matters)
then absorbs this term. S is finite since seeds are ground labels.
The comparison proof uses the original fixed q. The same argument
works with any uniform summable tail after multiplication by δₖ.

## Even the winner coins can carry too much information

Take binary unit rows e,z₁,…,zᵣ, with outsider winners gᵢ=zᵢ.
Put hᵢ=zᵢ+zᵢ₊₁ for i<r and hᵣ=zᵣ+e. Use r² outsider copies of
each h type. In price order take

    g₁, e, g₂,…,gᵣ, hᵣ,…,h₁, z₁,…,zᵣ.

Use an exact sample solve. With probability at least
1−r(1−q)^(r²) all h types are represented. On this event exactly
one hᵢ wins for each missing gᵢ and none for a present gᵢ. Indeed
greedy already spans the next coordinate when it reaches hᵢ,
starting with e and working backwards. The current coordinate
has appeared only in gᵢ among the preceding labels of the sample.

Remove the rows from the sample solution to obtain the seeds.
All gᵢ for i>1 pass because e is cheaper and the chain expresses
each coordinate using seeds and e. The first g₁ passes precisely
when **some** gᵢ was sampled. Follow the chain to the first sampled
unit. If there is none, the seeds are all even-parity vectors.
Every backup passes since its type was represented. Thus L is
empty except on the all-missed pattern, when L={g₁}.

Let p=(1−q)^r and let Y indicate this pattern on the winner coins.
The estimate 1[g₁ in L] errs with probability at most
η=r(1−q)^(r²). For large r, with binary entropy H₂ in nats,

    I(winner coins ; L) ≥ H₂(p) − H₂(η) = Ω(r p),
    E |L| ≤ p + (r+r³)η = O(p).

The first line follows since Y is recovered from L and the error
bit. This rules out charging even the mutual information with
just the winner coins to a constant times the batch size locally.
In particular one cannot fix the entire future tape and blindly
charge the information in the message at j. This example makes no
claim about an accumulation of such messages across levels.

## Replay a contraction by forcing inclusion

Consider a reached trial with input V, fixed contraction and rows.
Suppose its batch D consists of current outsider winners. Consider
a future trial on V−D after contracting D, with a new sample R and
**exact** greedy sample seeds. The same failed batch is obtained
by leaving D uncontracted and sampling R ∪ D.

Indeed D still win by restriction. Contracting winners preserves
the decisions on the other labels. Thus the ordinary seeds are D
plus the contracted seeds. These give the same spans at every
threshold and every member of D passes. The two full-instance
winner sets also agree off D.

For k+1 future trials assume exact solves and that D remain winners
in the uncontracted replay after the intervening contractions.
For example it suffices that all contractions are of current
winners. Force D into every replay sample. The argument above
iterates, and A agrees too, since D never fail and every other
label has the same sampling history in the future trials.

Given D, the ordinary reference experiment starts at V, ignoring
trial j altogether. Its tapes are independent of D. Conditioning
on sampling D in all k+1 trials costs exactly

    (k+1) |D| ln(1/q)

in relative entropy, using preassigned coins. Under the assumptions
above this gives the required law of A conditional on D. The
assumptions must hold almost surely in the forced experiment,
without any extra conditioning on successful replays. Passing to
A only decreases relative entropy. Averaging against this one
reference distribution bounds I(D;A) since the marginal law of A
minimises average divergence. Trial j influences A only through D,
so

    mⱼ(k) ≤ I(D;A) ≤ (k+1) ln(1/q) E |D|.                     (2)

This proves (1) whenever this replay is available throughout,
since retained batches are disjoint and paid in S. In the binary
chain the common good event at trial j has D empty or {g₁}, so
already for the next exact trial the conditional channel has cost
O(p). Even unconditionally add at most H₂(η) plus η times the
number of labels times ln 2, by revealing the bad-event bit and
bounding the information there by the sample entropy bound for
a binary vector. Thus the next trial receives only O(p) despite
the Ω(r p) information in L.

Two issues remain for the algorithm. Forcing a label into a
recursive sample does not force it into the returned cover.
Also an arbitrary losing label need not behave like a contraction
when included at its true price. A useful substitute for exact
replay would be a distribution on future outputs independent of
the batch with average divergence bounded as in (1).

[Lean](../../LinearMatroid/BatchReplay.lean) proves the exact greedy
identity with an arbitrary existing contraction. The channel
inequalities and construction are written arguments.
[Binary enumeration](../../scripts/check_batch_replay.py) covers
all represented-backup patterns through twelve coordinates and
small exact forced-inclusion instances.
