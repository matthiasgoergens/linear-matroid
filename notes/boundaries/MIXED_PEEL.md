# Choosing the cheaper certificate separately for every label

[Interleaving insertion and peeling](../prices/SWING_PEEL.md) lets a hidden set of
cheap insertions be omitted from both circuit width counts.

Minimise in a strict order extending the comparisons P already learned.
All computation on the unweighted matroid and transcript is free.
For a label x define

* L(x) as the worst, over completions where x loses, of the minimum
  number of further true comparisons certifying that x loses,
* W(x) by the same rule for winning.

An empty maximum is zero. A certificate can use any pairs. Knowing
which comparisons to request is free **only in this definition**.

**Theorem.** A deterministic algorithm finds the entire optimum with
at most

    ∑_x min(L(x), W(x))

further comparisons. It can actually decide an arbitrary prescribed
set H of labels at cost at most n times the largest minimum on H.
The algorithm need not guess any membership bits. Its operations
are ordinary minimum and maximum queries on explicitly chosen sets.

For example, it suffices to expose a positive fraction of labels
with one bounded certificate cost in expected linear comparisons
on each minor. Their cheap directions may differ. Decide them, contract
the winners, delete the losers and repeat on a geometrically shrinking
ground. We have no such preparation for arbitrary matroids yet.

## What is the certificate cost?

For each ideal I of P, contract I and restrict to the labels available
immediately after I. Call the resulting matroid N_I. Then

    L(x) = max { |C| − 1 : C a circuit through x in some N_I }.

This equals the [simultaneous circuit bound](CLIQUE_PEEL.md#charging-a-single-simultaneous-circuit)
minus one. Use the dual with the order reversed to get W(x).
Both parameters can only decrease as comparisons are learned.

**Upper bound.** In any completion where x loses, choose an
inclusion-minimal ideal S inside its cheaper prefix such that x is
available after S and spanned by S. Let T consist of the maximal
labels of S+x other than x. For each y in T, removing y from S
leaves x available and makes x win. In particular y is essential
to the span of S. This implies

    r(S) = r(S − T) + |T|.

Indeed each y raises rank even over all the others, hence in any
order of adjoining them. Over I = S − T all of T+x are available,
T is independent, x is spanned, and removing any y from T destroys
the spanning property. Thus T+x is a circuit in N_I. Comparing
every member of T with x certifies the loss because everything in
S is below x or below a member of T. This uses |T| comparisons.

**Lower bound.** For a circuit T+x in N_I, put I first, then T,
then x, then the rest. For each y in T a certificate must contain
a comparison with y as cheaper endpoint and the other endpoint in
I ∪ T ∪ {x}. Otherwise move y to just after x. All old comparisons
remain valid by simultaneous availability, as do all certificate
comparisons, yet x now wins. These required comparisons are distinct.

This also shows equality with the maximum |T| from the minimal
prefix construction. A simultaneous circuit survives shrinking
I ∪ T to a minimal losing prefix, since no pivotal member of T
can be removed.

## Turning advice into an algorithm

Call x live if both outcomes remain possible. Enumerating ideals
decides liveness without comparisons. For example x can lose iff
it is spanned by the largest legal prefix before x, and it can win
iff it raises rank over its forced predecessors.

1. At the start assign each label budget b(x) = min(L(x), W(x)).
   While there are live labels, choose a live x of minimum budget.
2. Use the cheaper direction for x. Describe the losing direction.
   Find any inclusion-minimal losing prefix S for x as above, now
   among *all* legal prefixes. We need no knowledge of the actual
   cheaper prefix. Form T as above.
3. Find the heaviest y of T+x by a tournament, recording its
   comparisons. This costs |T| ≤ b(x). Repeat with the refined order.

**Why there is progress.** The whole of S+x except y must precede
y after the tournament. Since T+x is a circuit over S − T, y loses.
Moreover every member of T was live. Indeed it can trade places
with x immediately after S minus that member, changing which of
the two wins. These are [possible exchanges](../exchanges/SWAP_COMPONENTS.md).
For the winning direction the reversed dual tournament finds a
minimum and certifies a winner. Leave all labels in the ground
until termination so every later bound concerns a refinement of P.

The algorithm may choose the same x repeatedly. Charge the bill
to **y**, which was live and has budget at least b(x). It cannot
be charged again. Summation proves the theorem. For the prescribed
set variant simply choose live anchors in H until none remain.
Even if every tournament settles a label outside H, at most n
tournaments occur. One can also take the cheapest currently
available minimal witness in either direction across all live
labels. Its cost is at most the smallest live budget.

Inclusion-minimality matters. In a rank-two uniform triple x,a,b
plus a coloop y with a,b cheaper than y, the whole ground has
just two maxima x,y and permits x to lose. Its heaviest maximal
label could be y, which always wins. Minimising the number of
maxima before imposing inclusion-minimality is unsafe.

## A connected separation of the estimates

Start with U(2,4) on r,b,p,q. Replace r by m parallel branches
of two elements in series, called red. Replace b by the dual
construction, m stages in series of two parallel elements each,
called blue. Assume m ≥ 2. The only order information is every
red cheaper than every blue. Labels p,q are unconstrained.

For a subset let a count red pairs hit and d count blue pairs hit.
Let u indicate a full red pair, v indicate d=m, and e count p,q
present. The rank is

    a + min(d,m−1) + min(2,u+v+e).

For a direct check, represent r,b,p,q by four pairwise nonparallel
vectors in a plane over the rationals. Give each red pair its own
fresh coordinate vector f and use columns f and r−f. For blue take
m−1 further fresh coordinate vectors followed by b minus their sum,
duplicating each column. Projecting away the plane gives the first
two terms. The remaining span in the plane gives the last term.
Duality interchanges red and blue by the complement rank formula.

Whenever any red is available the prefix contains no blue and no
blue is available. Deleting the blues leaves circuits of size at
most four, either two full red pairs or one full pair with p,q.
Contraction cannot increase maximum circuit size. Hence L ≤ 3
on red and symmetrically W ≤ 3 on blue. Even charging n each
for p and q, the mixed estimate is linear.

After contracting all red and p, one blue from every stage forms
a circuit. Thus every blue has L ≥ m−1. Dually every red has
W ≥ m−1. Every optimum rejects at least m blues and takes at
least m reds. Both separate sums, even restricted respectively
to actual losers and winners, are quadratic. This separates
the estimates only. It is no lower bound on one-direction algorithms.

The exchange graph is connected. Each red belongs to a circuit
with its mate and p,q at the empty prefix. Put the mate and one
of p,q first to witness exchange with the other. The dual argument
links every blue to both p and q as well.

## Verification

[MixedPeel.lean](../../LinearMatroid/MixedPeel.lean) proves pivotality
from minimality, the exchange and rejection steps, the rank
identities, persistence of pivotal labels, the necessary comparisons
in a certificate and the one-step amortised bound. Enumeration,
the dual interpretation, iteration and the example above are
mathematical arguments. [The checker](../../scripts/check_mixed_peel.py) compares
both width definitions, checks refinements and runs the mixed
algorithm on random binary and Vámos instances. It checks the
connected example separately at m = 2,3.

[Redirecting certificates](../lower-bounds/REDIRECT.md) finds all labels with a
one-comparison certificate on the actual completion in expected O(n)
comparisons, even if no small minimal prefix exists.
