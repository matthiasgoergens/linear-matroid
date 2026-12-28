# Forecast from the smallest earlier upper bound

What if we cannot afford even one bit per [wire](WIRE_FORECAST.md)?
An earlier report on a target can tighten the offers of **all**
its neighbours. Equal offers then cost only one rejection together.
This gives a different sufficient condition for linear preparation
and a necessary obstruction involving **many** triangular submatrices.

## A graph parameter

Fix a bipartite graph of true directions from cheaper sources to
dearer targets. At target t choose distinct neighbours s₁,…,sₖ
and distinct other targets i₁,…,iₖ. Require

    sⱼ → iⱼ,       no edge sⱼ → iₐ for j < a.

Thus all rows meet t, with a triangular pattern on the other
columns. Write h(t) for the maximum k, zero if none. We can require
the other targets to precede t in the processing order.

For a public menu of at most 2^C graphs, take W to bound

    Σ_t log₂(1+h(t))

summed in both time orientations. In the second orientation reverse
the directions and reflect ranks, keeping processing time unchanged.
There is a deterministic comparison preparation using

    O((n log₂(K+2) + C + W)/ε)

comparisons. It gives the [forecast chain guarantee](FORECAST_CHAIN.md)
simultaneously for every correct graph in the menu. Excluding at
most εn labels per graph, every edge is certified or the later
bracket is strictly inside the earlier one with less than 1/K of
its rank count. The graph can be specified by a basis mask for
an arbitrary matroid. Weights use a strict order with public tie breaks.

For example if the **missing** edges contain no complete bipartite
graph with a sources and b targets, h(t) < a+b. Take the first a
rows and last b columns of a longer triangle. We can test this
locally on neighbours of each hub, and average the logarithms.
An arbitrarily dense graph may pass without a supplied network.

## One request

Use [the earlier grid](GROUP_FORECAST.md#what-the-earlier-report-supplies).
Every mutual nonnested pair of omitted labels gives a grid point
of the earlier source in the later target's interval [l,u]. Send
the classification of each source grid against its own rank.
Low requests are unchanged. For a high request, let z(s) be the
least grid point at least the rank p(s) of the source. Each visible
source offers its z(s). Some neighbour s satisfies

    l ≤ p(s) ≤ z(s) ≤ u.

The decoder knows the graph and previous reports. Maintain

    c(s) = min(z(s), all u(i) for earlier adjacent targets i).

Here earlier means before the **current** request. Include even
reports made before the source became visible. Use all earlier
omitted targets in this orientation, regardless of which were
marked. Every such u(i) bounds p(s) from above. The witnessing
c(s) is therefore still in [l,u].

Divide the visible neighbours into fresh offers c(s)=z(s) and
old offers c(s)<z(s). Send the class of one witness. In that
class list the **distinct** caps in descending order. Send the
zero-based index k of the first value at most u. It is at least
the witnessing cap, so it predicts a rank in the interval. In
particular the decoder does not use u until after predicting.
A self-delimiting index costs 2 floor(log₂ k)+2 bits with the
log term taken as zero for k=0. The leading class bit is extra.

## What the rejected values prove

Each rejected fresh value charges one source. After this request
the cap at that source is at most u, strictly smaller than its
original offer. It can never pay again. Thus all fresh index
messages cost O(n) in total.

For an old rejection choose a source s giving the value and a
previous target i attaining its cap. Order these choices by
decreasing cap. The sources and previous targets are distinct,
since the values are distinct. A source cannot touch a later
column in this list, since that would already have given it a
smaller cap. This proves k ≤ h(t), and the old index messages
cost O(n+W). The insertion tree, marks and grid classifications
cost O(n log₂(K+2)) bits. [Causal forecasting and the two final
searches](FORECAST_CHAIN.md#from-messages-to-marks) now give the
claimed preparation, including the step from mutual to uncertified.

There is a stronger simultaneous restriction. Record each old
rejection as (s,i,t). Then

* i precedes t and u(i)>u(t).
* No earlier neighbour j of s before t has u(j)<u(i).
* No ordered pair (s,i), (s,t) or (i,t) repeats in its respective
  positions. In particular once (s,i) pays, the new cap is
  strictly below u(i).

The last two pair restrictions follow from distinct values at
one request. Consequently W can be replaced by the maximum sum
of log₂(1+kₜ) over such simultaneous triangle families, where
kₜ is the number of triples at t. Allow arbitrary upper endpoints
in [1,n] when taking the maximum. This can be checked by free
enumeration. Alternatively bound the sum by n log₂(1+B/n) if
all families have at most B triples, by concavity in each orientation
(with n counting both sides). A further restriction holds for
the actual triples. Both earlier target i and current target t
have ranks inside the source bracket, since

    p(s) < rank(t) ≤ u(t) < u(i) = c(s) < z(s)

and p(s) < rank(i) ≤ u(i). This also holds if i was reported
before the source.

## Why the bill can still be large

For prime q put N=q². Take N points over the residues modulo q
and N lines y=ax+b. Distinct lines meet in at most one point,
since a nonzero slope difference is invertible. Use a source
for each point and a private source for each line. Give point
sources initial offers 5N and line sources offers 3N−i for
zero-based line index i. Preload point j by a target of upper
endpoint 4N+j and private line source i by a target of upper
endpoint 2N−i. Give each preloading target a private helper
with offer equal to the endpoint, so every preload is valid.
Source prices and lower endpoints can all be one in this abstract
request problem.

Now process the lines in index order. Target i sees its private
source and the q points on its line, with upper endpoint 3N−i.
The private source witnesses the query. All q point caps exceed
the endpoint and are old. They are distinct, since initial caps
are distinct and no previous line updated two of these points.
Thus the specified descending scan pays Θ(N log q) bits on O(N)
labels, with q³ old rejections. This also realises the simultaneous
triangle obstruction. It is a cost example for this particular
decoder. Even choosing the smallest offer immediately succeeds on
the line queries. We have no lower bound here for other encodings,
for the actual comparison preparation, or for optimisation.

## Checks

[RecordCaps.lean](../../LinearMatroid/RecordCaps.lean) verifies the
tightening and witness invariants, the descending scan, the
fresh and repeated-pair exclusions, the triangle and empty
rectangle implications, and the index code. The assembly into
a preparation, the summation and the example are written proofs.
Run `python3 -B scripts/check_record_caps.py` for independent replay on
2,000 random streams and the plane construction through q=31.

[Reading the changes from either end](CAP_WINDOWS.md) removes the
plane obstruction by recovering the last few drops from counts.
