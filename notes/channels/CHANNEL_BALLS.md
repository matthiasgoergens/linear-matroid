# Constant separation of covariance rows at a fixed time

The [assignment argument](CHANNEL_ASSIGNMENT.md) separates good
labels in different blocks by Ω(a/log K) in covariance row distance,
including at a short **later** observation time. At a single time
the log K loss can be removed altogether. Here is a deterministic
proof. It uses positive semidefiniteness in an essential way.

## A graph lemma

Let C be a Gram matrix of vectors x_i. Join two labels when
their rows of C have Euclidean distance at most u>0.
Fix ε>0 and put ρ=(1+ε)^(-1/4). We can partition the labels
into blocks and mark at most ε times the number of labels bad,
so that

* no edge joins good labels in different blocks,
* in each block, ‖x_i−x_j‖² ≤ 100 u/(1−ρ)^4.

The first property concerns **row** distances. The second concerns
the original vectors, which may live in a completely different space.
The same conclusion holds for any subgraph of the specified graph.

In the remaining induced graph choose the smallest integer R≥0
for which some centre o has

    |B(o,R+1)| ≤ (1+ε)|B(o,R)|,

where balls use unweighted graph distance. Take B(o,R) as one
block, remove its outer boundary as bad singletons, and repeat.
All earlier radii grow fast at **every** remaining vertex. Hence
for any such v and 0≤j≤R,

    |B(v,j)| ≥ (1+ε)^j.

Let p(v,j) be the uniform probability vector on this ball, extended
by zeros to the original labels, and X(p)=∑ p_i x_i. If p,q are
supported on sets whose cross distances are at most D in the graph,

    ‖X(p)−X(q)‖² = ⟨C(p−q),p−q⟩
                   ≤ D u (‖p‖₂+‖q‖₂).

Indeed C(p−q) is an average of column differences, equal by symmetry
to the corresponding row differences. The graph paths bound each
by Du. No bound on the lengths of the individual x_i is needed.

For consecutive balls at v take D=2j+1. The distance of the
averages is at most 2√u (j+1)ρ^j. Summing from j=0 to R−1
costs at most 2√u/(1−ρ)². For v in the chosen block the averages
on B(v,R) and B(o,R) have D≤3R, hence distance at most
√(6Ru)ρ^R ≤ 3√u/(1−ρ)². Thus x_v and x_o are at distance at
most 7√u/(1−ρ)². For two arbitrary members compare their radius R
balls directly with D≤4R, giving the same bound of 7√u/(1−ρ)²
between their original vectors. This proves the stated looser bound.
The removed boundaries have the promised total size by summation.

## Application to the prefix channel

In each active band [a,2a) of [the band proof](CHANNEL_BANDS.md)
take x_i=A_i−p_i in posterior L². Their Gram matrix is C and

    ‖x_i−x_j‖² = d_ij − (p_i−p_j)² ≥ min(d_ij/2,a/2).

The last inequality uses |p_i−p_j|≤min(d_ij,1−a).
Use the graph lemma with u=a(1−ρ)^4/1600. Inside a block
d_ij≤a/8, so the regularity test bounds its size by K. The bad
mass is at most 2ε times the band mass. The graph may use the
full covariance rows since restriction to the band can only
decrease distances. This proves constant row separation for good
crossing pairs, independent of K.

## What would improve the general bound

Choose the blocks at t as above. For v uniform in the integration
argument with the derivative weight proportional to 1/√(Δ−v),
let H_v contain same-band good crossing pairs with later row
distance ≤u/2. A sufficient stability condition is

    E ∑_bands a ν(H_v) ≤ ε W,

where ν is maximum matching size. Here good excludes the static
boundary and the usual tiny, irregular, band and marginal drift
exceptions. Indeed the endpoints of a maximal matching cover
the edges and their later masses are comparable with a. Include
those endpoints in the derivative loss calculation only. The
algorithm need never see them. All other crossing pairs have
the required separation, including the different-band pairs by
the old argument. With Δ=c₀h/B and constant μ small compared
to u/a, [the time integral](CHANNEL_TIME.md) would then require
only g≤c T/B. This would give O(n log log n) expected comparisons.
The matching estimate remains open for this construction.

A tempting stronger condition asks that almost all individual
covariance rows move by at most u/4. This fails even for a prefix
uniformly distributed on two complementary halves of m labels.
Write X for the bit choosing the half. After time t the covariance
is Var_t(X) ssᵀ for a fixed sign vector s. Its rows have Euclidean
length √m Var_t(X). At t=c/m the posterior log odds have law

    ±c/2 + √c Z

with Z standard normal and the sign given by X. Over a further
time c'/(m log m) they receive an independent Gaussian increment
conditional on X with variance c'/log m. On any compact interval
of log odds away from zero, the variance as a function of log odds
has derivative bounded away from zero. With constant probability
the row movement is therefore Ω(√(m/log m)) for **every** row.
Here h is of order 1/m and B of order log m. Yet equal rows stay
equal and opposite rows stay well separated on that event. This
is why bounding individual row movement wastes information.

[Lean](../../LinearMatroid/ChannelBalls.lean) checks the scalar energy,
geometric summation and peeling accounting. The graph and channel
arguments are written mathematics. [Finite checks](../../scripts/check_channel_balls.py)
test the diameter bound before geometric summation and simulate the
two-mask example.
