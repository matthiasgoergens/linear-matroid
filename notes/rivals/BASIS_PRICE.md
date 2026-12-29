# Pricing whole bases and conditioning on hidden groups

The [cycle sweep](CYCLE_SWEEP.md) uses a synthetic basis with the
correct membership probabilities. Getting the joint distribution
wrong costs an additive Δ, potentially linear. Here are two ways
to remove it. The first always works but can make the cycle test
harder to use. The second keeps the original test inside each
component of a mixture. The algorithm never sees the component.

Use n positive, natural logs, minimum bases and strict real orders.
Write G for the answer, μ for its law, T for a comparison transcript
including the coins and P for the comparisons learned. For any
matroid N below, K_N(P) consists of the N-answers of extensions of P.

## Exact prices

Write D for the positive support of μ. Give each label an independent
uniform Uᵢ on [0,1]. There are constants y_H for H in D such that

    B = argmin_{H in D} [U(H) − y_H]    has law μ.

Indeed maximise E min_H [U(H) − y_H] + Σ μ(H)y_H. Translation
does nothing. Set the largest price to zero. Raising every price
below −r to −r leaves the minimum unchanged since U(H) is between
zero and rank r. A maximiser therefore exists by compactness.
Distinct bases tie with probability zero. Difference quotients
bounded by one give partial derivatives μ(H) − Pr[B=H] there.
They vanish since the maximum is global on unrestricted prices.
For every H,K in D we have y_H − y_K ≤ |H−K| by taking any draw
on which K wins.

Put b(U) = U(B) − y_B and define the following deterministic
function of the comparisons using **fresh** uniforms.

    L(P) = E_U [min_{H in D ∩ K_M(P)} (U(H) − y_H) − b(U)].

Then for every adaptive experiment

    E_T L(P)² ≤ n I(G;T)/2.                                    (1)

To prove this draw U first and then draw T from its actual law given
G=B. This preserves the joint law of answer and transcript. For
each t the gap inside the expectation vanishes under U given T=t.
As a function of fresh U it changes by at most one per coordinate.
Indeed raising one coordinate by h raises each minimum by between
zero and h. The [bounded differences argument](WINDOW_SWEEP.md#real-information-from-a-synthetic-test)
therefore gives L(P)² ≤ n KL(law(U|t) || law(U))/2. Average and
use the Markov chain U → B → T. The same argument applies with any
score family whose changes across alternatives have range at most
one per coordinate, provided the minimiser has law μ.

## How to retain the cycle bound

Represent the priced objective on D as the lower envelope of pieces

    cⱼ(H) = aⱼ + Σ_{i in H} (Uᵢ − zⱼᵢ).

Each piece can have its own domain, the bases of a matroid Nⱼ
contained in D. We need equality with the envelope for all H in D.
Singleton domains always suffice. More generally, when D itself is
a matroid basis family, use one piece per A in D with cost
U(H) − y_A + |A−H|. This is affine in the membership bits and the
price inequality proves equality of the envelope.

Let bⱼ be the minimum of piece j. Pointwise the gap in (1) is exactly

    min_j [ bⱼ − b + min_{H in K_{Nⱼ}(P) ∩ K_M(P)} (cⱼ(H) − bⱼ) ].       (2)

A globally compatible H realising the envelope on piece j is also
optimal in Nⱼ for that same real order, since all its bases are
M-bases. Conversely every candidate in (2) is globally compatible
and its piece cost is at least its envelope value. Dropping the
global compatibility requirement gives a lower bound since local
optimality alone may fail globally. This lets us apply the ordinary cycle sweep to
each piece, giving

    L(P) ≥ E_U min_j [ bⱼ − b + W_{Nⱼ}(P,U−zⱼ) ].

Thus a cheap alternative piece can defeat the cycles of the winning
piece. Singleton domains make this last bound zero. The exact
calibration alone gives no universal linear algorithm.

## A mixture can be much easier to analyse

Take any hidden J, possibly with exponentially many values. Generate
it from G and fresh randomness, so T and J are independent given G.
Suppose G given J=j is distributed as the greedy answer of Nⱼ with
independent uniform scores shifted by zⱼ. Here every Nⱼ-basis must
be an M-basis. There is **no** envelope condition. In particular
a mixture decomposition of μ can be used by sampling the component
from its posterior given G. Let

    wⱼ(P) = E_U W_{Nⱼ}(P,U−zⱼ),
    dⱼ(P) = Σ_{i,k comparable in P, i<k} qⱼᵢₖ³ / 12,

where q is the synthetic threshold partner probability in that
component. Then

    E_{J,T} dⱼ(P)² ≤ E_{J,T} wⱼ(P)² ≤ n I(G;T)/2.             (3)

Condition on j. The true answer is optimal on Nⱼ as well. Apply
(1) there with ordinary additive prices, then use the cycle and
[window](WINDOW_SWEEP.md) bounds. Finally
I(G;T|J) = I(G;T) − I(J;T). In particular there is no H(J) bill.
The averages use the **joint** law of J,T, with fresh scores only
inside w. The argument also works if the analyst chooses J after
seeing T, adding I(J;T|G) to the information on the right whenever
the conditional synthetic law assumption holds.

For a concrete nonadaptive test, sort the unordered pairs by
E_J qⱼᵢₖ³. Compare the first m of them. If the sum of these m
numbers is s, Jensen and (3) guarantee at least s²/(72n) nats.
Thus on the [hard priors](HARD_SPLITS.md) every such decomposition
must spread all but o(n) of this mass outside **any** O(n) pairs.
The decomposition and the pairs can be chosen together. For a fixed
list the objective s is linear in the mixture weights.

## Why conditioning matters

Take m independent parallel classes of two labels each in the
matroid. Under the real prior a fair global bit names a preferred
side. Given the bit each pair independently takes that side with
probability 0.99. Put the selected labels first to realise this
law, or use any conditional order realising each basis.

All unconditional marginals are fair. Without shifts the synthetic
raw cost is m/3. Under any coupling to the real answer, sample the
hidden bit given that answer. Taking the preferred side everywhere
costs at least the smaller of two independent sums of m uniforms,
in expectation at least m/2 − √(m/6)/2 by Cauchy–Schwarz. The
exceptions save at most 0.01m in expectation. So
Δ ≥ (1/6 − 0.01)m − √(m/6)/2. Even comparing half the private
pairs gives just floor(m/2)/6 expected compatible loss when those
are the only comparisons retained. The old bound with Δ gives no
positive information guarantee from this loss.

Given the bit use shift 1−√0.02 in favour of its preferred side.
The other side wins with probability 0.02/2 by triangle area.
Each private partner probability is √0.02, the overlap length.
Thus (3) gives linear information from those same comparisons.
Here one can of course count the independent bits directly.
At zero exception probability all private comparisons together
give just one bit and the conditional partner probabilities vanish.

## Discrete check and proof scope

For integer costs on finitely many equally likely rows, assign
answers to rows with prescribed counts at minimum total cost.
Draw an arc a → b for each row assigned b, with gain equal to
its cost at b minus its cost at a. A positive closed walk would
contain a positive simple cycle. Its distinct destinations use
distinct rows, so reassigning them to their predecessors preserves
counts and improves cost. Longest walk gains from a fixed root
are therefore finite prices making every assigned answer optimal,
allowing ties. This version needs no calculus.

[Lean](../../LinearMatroid/BasisPrice.lean) proves existence of the
integer prices from the closed walk inequality, the price difference
and envelope lemmas and the common lower bound across pieces for
rational costs. The probabilistic and information statements and
the reduction from optimal assignment to no positive cycle are
written proofs.

## Opening only part of a basis at a time

A prior can kill every full-support mixture test above. In m ≥ 2
private pairs take the uniform law on orientations of even parity.
No two answers in the support differ by a single exchange. Every
matroid with bases inside this support has just one basis by basis
exchange. Consequently every component in (3) has zero partner
mass. Yet comparing m−1 prescribed pairs gives m−1 bits.

Here is a stronger rule that permits hidden projections, overlap
and even a different analysis tree for each realised transcript.
It uses **conditional** partner probabilities. In particular it
does not pay the entropy deficit in the [forced bit bound](FORWARD_DEGREE.md).

Fix t. Construct a finite tree reading a basis H. Run the *same*
tree under two laws, the original μ and the posterior μ_t. At any
node v let ν_v be the law under μ conditional on reaching v.
Importantly this calculation holds the design fixed and ignores
the evidence t. Allow arbitrary uncharged branches testing functions
of H, including random channels with the same kernel in both runs.
For a charged node specify a matroid N_v on m_v > 0 original labels
and a function X_v(H) taking values in its bases such that

* under ν_v the law of X_v is the synthetic greedy law for N_v
  with some shifts,
* whenever H at the node is realised by an order extending P_t,
  X_v(H) is optimal for N_v on that order.

Branch on X_v. One example uses the true exterior winners to project
onto a subset and branches first on the identity of the projected
matroid alone. The interior answer is optimal there. One can also
retain just a few feasible substitutions. For a pair first branch
on whether it is a fundamental exchange at H, without disclosing
the direction. On the active branch the cheaper endpoint is the
one in H, so the rank-one pair works with any conditional bias.

Let w_v be the expected cycle bound on this local matroid with
fresh scores and the restricted comparisons. Then

    E_{t,H~μ_t,path} Σ_{v charged on path} 2 w_v²/m_v ≤ I(G;T).    (4)

The path notation means draw t first, then H from its posterior.
Indeed fix t and apply the divergence chain rule to the path.
Its divergence is at most KL(μ_t || μ) by data processing. At
each charged node the posterior branch law is supported on the
compatible answers. The proof of (1) works verbatim at this node.
Draw the synthetic uniforms conditional on their answer, mixing
with the posterior branch probabilities. Their divergence from
fresh uniforms equals the branch divergence because the cells
partition the space. The gap vanishes there, proving the charge.
Average with the posterior visit probabilities and then over t.

An even stronger local charge is minus the log of the ν_v mass
of compatible branch answers, by conditioning on that event in
the divergence formula. This also works for arbitrary branch laws.
For an active compared pair this is exactly the conditional surprise
of its orientation. In the parity example the first m−1 charges
are ln 2 apiece. The last vanishes.

### A comparison selection rule

Build one tree before the experiment by opening active pairs as
above, with arbitrary intervening uncharged branches. For each pair
add up the original visit probabilities of its active nodes times
their conditional binary entropies in nats. Compare the m pairs
of largest resulting weight. Their **sum** lower bounds I(G;T),
since every bought orientation is determined at an active node
and averaging its surprise recovers the original entropy term.
Repeated requests on a path have zero further entropy. In particular
the top O(n) weights must total o(n) on every hard sequence, even
when optimising the hidden tree. Only the list of comparisons is
needed at run time.

This last rule has a genuine restriction. If every full comparison
list of size O(n) is weak, changing the hidden tree alone cannot
help that rule. Equation (4) still allows the real algorithm to
make adaptive comparisons and exploits comparisons inferred by
transitivity. Finding enough charge for every hard prior remains
open. The tree and entropy arguments here are written proofs.

[Resampling one price](PRICE_SWITCH.md) analyses joint changes under Gaussian prices calibrated to the whole answer law.
