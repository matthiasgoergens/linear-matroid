# Can padding turn every matroid into a repeated union?

[Choosing a proxy after comparisons](SIX_PROXIES.md) costs exactly
one comparison per Vámos block for zero error. The same choice
works with six hidden inputs inside a larger submodular minimum.

[Scaling unions](UNION_PILOT.md) helps when each constituent occurs
many times. Even allowing arbitrarily many auxiliary labels followed
by arbitrary contractions and deletions, **three or more copies of
each constituent exclude the Vámos matroid**. We do not settle two.

In fact, on a fixed visible ground set of size n, representability
this way for arbitrarily high multiplicities is equivalent to being
a minor of a transversal matroid. These are structural statements.
The size of a representation may be prohibitive for optimisation.

## A common price

Delete first, replacing a dependent contraction set by a basis C of
it and deleting the remainder. Write E for the visible labels. By
the matroid union rank formula and independence of C the visible rank is

    r(X) = min over T ⊆ C ∪ X of f(T) + |X − T|,
    f(T) = Σ d_j r_j(T) − |C ∩ T|.

Here each multiplicity d_j is at least d. Thus f is nonnegative,
dominates r on visible traces and is submodular. Every submodular
defect is zero or at least d. We can assume every nonempty hidden
set has positive cost. Indeed the union Z of hidden zero sets costs
zero, adjoining it never increases cost, and we may contract it in
each constituent and remove it from C since f(Z)=0.

For a cyclic X (no coloops in the restriction), any minimiser contains
all of X. Omitting x would pay at least r(X−x)+1. Call such a
minimiser a lift of X.

Take lifts T_i of some cyclic sets. Let Q_k be the labels in at least
k lifts, for k from one to the number of lifts. In each constituent
take a greedy basis B_j in decreasing order of multiplicity of label
occurrence in this list. The modular function

    h(T) = Σ d_j |B_j ∩ T| − |C ∩ T|

lies below f with equality on every Q_k. Consequently

    Σ f(T_i) − Σ f(Q_k) = Σ (f(T_i) − h(T_i)).

If this gap is below d every lift is tight for h. Tight sets contain
the empty and full sets and are closed under union and intersection.
Thus applying any monotone Boolean function to the membership columns
gives another tight set (use disjunctive normal form). If the output
columns preserve the number of occurrences of each label, the total
cost stays unchanged by modularity.

## Five lifts suffice

Use four disjoint pairs A,B,C',D, writing C for C' in this section
only. The rank-four bases are all four-sets except AB, AC, AD, BC, BD,
where juxtaposition denotes union. This defines a matroid since two
forbidden sets meet in at most two labels, so at most one exchange
candidate fails when there are multiple choices. Each forbidden set
is a circuit of rank three.

Take lifts F,U,W,V,Y in the displayed order with F inclusion-minimal.
The intersection and union of U,V cost 2 and 4 respectively by the
visible lower bounds C and ABC and submodularity. Likewise for W,Y.
Hence U∩V and W∩Y are disjoint since their union contains CD of rank
four and hidden nonempty intersections cost at least one.

Intersecting F with U∪V preserves optimality by submodularity and the
nested traces AB ⊆ ABC. Thus F ⊆ U∪V by minimality, and similarly
F ⊆ W∪Y. Intersecting F with each individual other lift costs two,
again by the visible bounds 2 and 4. Now F∩U and F∩V have union F
of cost three. Their intersection I costs exactly one since the
defect cannot be one. Likewise J = F∩W∩Y costs one. These are disjoint
hidden sets. Their union costs two by positivity and exclusion of
defect one. This union is precisely Q₄, since four votes require F
and a full pair among (U,V) and (W,Y), and either full pair within
F forces another vote.

The first three levels contain the visible traces E,E,AB. Thus the
sorted sum is at least 4+4+3+2 = 13, leaving gap at most 15−13 = 2.
For d ≥ 3 all lifts are tight. Use the following row map with columns
numbered from one. Empty and full rows stay fixed.

* Singletons 1,2,4 go to 4 and the others to 5.
* Pairs go to 45 except 24 goes to 34 and 35 to 35.
* Triples go to 345 except 123 goes to 145 and 145 to 245.
* Four-sets containing 145 go to 2345 and the others to 1345.

This monotone count-preserving map produces visible columns
A,B,CD,ABC,ABD. Their ranks sum to 16, impossible at total cost 15.

[Lean](../../LinearMatroid/UnionObstruction.lean) checks the row map, traces,
preservation of tightness for a submodular slack and the unit gap
calculation. The rank and representation arguments are written proofs.

## Arbitrarily high multiplicities

For d > n 2^n take one lift of every cyclic set. Their total cost is
below d so all are tight for a common h. Write L for the tight family.
Then

    r(X) = min over T in L of h(T) + |X − T|.

Indeed each term dominates r(X) by the trace bound and unit rank
increments. Removing coloops from X leaves a cyclic subset whose lift
attains equality.

Here is an explicit network for this minimum. Enforce membership in L
by infinite arcs i → j whenever every tight set containing i contains
j. This works since the smallest tight sets containing individual
members of T have union T whenever T respects the implications.
For a positive coefficient of h add that capacity from the vertex to
the sink. For each negative coefficient add its magnitude from the
source to the vertex, with total K over such arcs. Also add unit source
arcs for X. A cut with internal source side T costs K+h(T)+|X−T|
if it respects all implications. Thus maximum flow is K+r(X).
Infinite capacity can be replaced by K+n+1.

Split internal and sink arcs into unit copies. Make one resource per
copy, with successors the copies that can follow it. For each nonsink
copy create a mandatory dummy eligible for its own resource and all
successors. Each source unit is a job eligible for the first copies
at its endpoint. A set of source jobs fits alongside all dummies
exactly when it can route to the sink. Follow displaced dummies along
each path, with unused dummies taking their own resources. Conversely
distinct assigned resources prevent any path from merging or cycling.
By integral flow, contracting all dummies and the K fixed source jobs
(feasible by X empty) gives exactly the required transversal minor.

Conversely start with a transversal presentation. Add d−1 private
labels per resource eligible only for that resource. Take d copies of
this enlarged matroid in union. This permits capacity d per resource,
since assignments can be coloured independently at each resource.
Contract all private labels to recover capacity one, then take any
desired minor. This works for every positive d.

## How much low multiplicity is necessary?

For an exact representation of t disjoint Vámos copies, even allowing
additional constituents of multiplicity one or two, **at least t
assignments must use those constituents** in every partition of a
lifted basis including the independent contracted labels.

Drop these constituents before contraction. The remaining union H
is a quotient of the full union M. Indeed if x increases H-rank on
X then it does so on every subset, so in the union rank formula for
H joined with the dropped union every candidate for X+x pays at least
one more than its counterpart for X. Thus the rank gap is nondecreasing,
also after common minors by subtracting the gap on the contracted set.
Contract preceding blocks and restrict to the next block. The quotient
differs there by the obstruction, hence loses at least one rank on
that block by monotonicity. Telescoping gives gap at least t, already
before contraction. Removing the low assignments from the lifted basis
leaves an H-independent set, proving the claim.

This limits fixed padding reductions. It gives no lower bound on
adaptive optimisation.
