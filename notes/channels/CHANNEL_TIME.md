# Charge the slack across all observation times

The [band proof](CHANNEL_BANDS.md) spends the entire variance budget
g at a single observation scale. A weighted integral avoids that loss.

Use the [prefix channel](CHANNEL_SPLIT.md#1-a-time-interval-with-enough-uncertainty)
and let R=E[1_G | A] be the mean basis given the whole prefix.
Write p(t)=E_t A, b(t)=E_t R, V(t)=E‖A−p(t)‖², g=E‖R−E R‖².
The mean slack at time t is

    s(t)=E rank(A)−E[p(t)·b(t)] = E[(A−p(t))·(R−b(t))].

This is nonnegative since b(t) lies in the base polytope.
The posterior martingales converge in mean square to A and R
since the observations recover the finite mask. Their diffusion
matrices are C(t)=Cov_t(A,A) and D(t)=Cov_t(R,A). Thus

    s(t) = ∫_t^∞ E ⟨C(x),D(x)⟩_F dx,
    ∫₀^∞ E ‖D(x)‖_F² dx = g.

These follow by the product rule or the martingale isometry. Also
−V'(x)=E‖C(x)‖_F² and ∫₀^∞ V(x)dx=2 ln(2) T by entropy decay,
where T is the initial mask entropy in bits. Consequently

    ∫₀^∞ s(t)/√t dt
       ≤ 2 ∫₀^∞ √x E[‖C(x)‖_F ‖D(x)‖_F] dx
       ≤ 2 √(2 ln(2) T g).

The first inequality integrates the absolute bound in the other
order. The second uses Cauchy–Schwarz and
∫ x (−V'(x)) dx = ∫ V(x) dx by nonnegative integration.

## Choose a time for prediction

Let t* be the entropy half-life. Sum h V(2h) over dyadic intervals
[h,2h] descending from t*. The sum is at least half the integral
of V up to t*, since the upper sum ∑ h V(h) is at most twice
the lower sum. Intervals with V(h)>4V(2h) contribute at most half
the lower sum by this same comparison. Discard also h<cθ for
a small absolute c, where θ=T/m. This costs ≤2cθm. The remaining
intervals have total lower sum Ω(T).

For the ramp application also discard hW < c′T/B, with W=V(2h)
and B=log₂(2/θ). The [half-life bound](CHANNEL_SPLIT.md#1-a-time-interval-with-enough-uncertainty)
gives t* = O(B), so the dyadic range from cθ to t* contains O(B)
intervals. This additional discard costs O(c′T) in the lower sum.
Choose c′ small before averaging slack. Thus hW ≥ Ω(T/B) as well.

On each take t uniform over its first half. Since
h E_timing s(t)/√h ≤ 2√2 ∫_h^{2h} s(t)/√t dt, some interval satisfies

    E_timing s(t) ≤ O(√(g/T) W √h),       W=V(2h).

The interval still has V(h)≤4W, W≥Ω(T/B), h≥Ω(θ) and h≤O(B),
where B=log₂(2/θ). For the ramp application hW≥Ω(T/B) also
holds by the extra discard above. The 4 in place of 2 changes only absolute
constants. These are all the time estimates needed in the band
proof when using this slack bound. The chosen interval is fixed
by the prior, independently of all observations.

## Consequence

If the band interpolation permits μ=Ω(B^(−r)) and Δ=Ω(h/B),
then μ W √Δ dominates the new mean slack by an arbitrarily large
constant whenever g≤c T/B^(2r+1) for sufficiently small c.
In particular the original separation at r=2 gives exponent five.
[Regularised assignments](CHANNEL_ASSIGNMENT.md) give r=1.
