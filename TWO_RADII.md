# Two radii for Gaussian prediction

In the [Gaussian lemma](HEAT_WINDOWS.md) put D=ln(2m/N).
We can raise the admissible slack to

    s ≤ c N/√D.

We still predict u=Ω(N) labels with mean error ≤δ/2 per retained
label. Moreover either the comparison cost is O(m) or we predict
u=Ω(DN) labels at cost O(mD). All constants may depend on δ and q.

Keep the same centres and radius-a/4 balls as in that proof. Count
the labels within a/32 of any retained centre. Write J for this set.

## Many nearby labels

If |J|≥DN use the original proof unchanged except for the final
width count. On J we have w≥M/2−a/256≥M/4. Hence W≥MDN/4.
The total prediction width is Ω_τ(W/D)=Ω_τ(N), enough even for
slack cN when c is small. Retaining three quarters of the width
keeps Ω(DN) labels. Sorting the balls costs O(mD).

## Few nearby labels

Otherwise shrink the support to radius a/64, leaving a gap of a/64
to the exterior of J. In the profile of section 1 replace a by
a'=a/16 and use

    K = (8/a') ln(16(1+D)),     b=1/(8K),    M=b+a'/64,
    h = M/(4(1+D)).

The same profile inequalities (A) hold everywhere since the boundary
value b/(16(1+D)) is below h. At least N/2 centres have maximum
width M−h, giving W≥MN/4. Use local jitter dᵢ=τ(wᵢ+hᵢ) with

    hᵢ = h on J,     hᵢ = MN/(4m) off J.

Then ∑ hᵢ≤MN/2≤2W. Take t=c₂/D≤1/2, choosing c₂ sufficiently
small depending on q and τ. Since K²/D is bounded for D≥ln 2,
the exponential moment estimate (2) still applies. For pairs
charged to i in J use exactly the old bound Qᵢ. In particular
E Qᵢ≤dᵢ².

For i outside J the local jitter can be much smaller than τh.
But if a deficit is charged to i, the other endpoint has positive
width and lies at distance at least a/64 from i. Thus Rᵢ≥a/256.
Use instead

    Qᵢ = M² 1[Rᵢ≥a/256].

This dominates the deficit since uᵢ=0. In (1) take r=⌈D⌉.
The probability is at most (256 C √(tr)/a)^(2r) by Markov.
As r/D is bounded, we can make the base at most τ/(2e).
The probability is then at most τ² exp(−2D)/4 = (τN/(4m))²,
so again E Qᵢ≤dᵢ². The derivative bound and integration follow
as before using ∑ dᵢ≤3τW. The total width is Ω_τ(N/√D),
as required.

Only labels of positive width ever enter active fragments. The
other labels may be contracted using the known scores without
inspecting their weights. Sorting the positive-width parts therefore
costs O(|J|D)=O(ND²)=O(m) since D² exp(−D) is bounded.
