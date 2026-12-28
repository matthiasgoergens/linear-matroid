# What the two trees can encode

The order used in [the third clock](THIRD_CLOCK.md) is easy. All columns
of T are cheaper than all identity columns and T is invertible. What if
the assignments of nodes to leaves and the weight order are both arbitrary?

**Theorem.** The following comparison bounds are equivalent, either
deterministically or in expectation on every input. All matrices are binary.
Costs exclude all work on the public representation.

1. O(p) for the opposite-half trees below, with p leaves per half.
2. O(r+c) for [Iᵣ | M] with at most three ones per row and per column of M.
3. O(r+c+e) for [Iᵣ | M] with e ones in M.
4. O(r+c+w) for [Iᵣ | M] given an XOR circuit with w wires computing M.

Here M has r rows and c columns. The theorem gives reductions, leaving
all four bounds open in this argument. In particular the circuit in 4
can have arbitrary depth and is supplied **only once**. The sufficient
condition in [Wire gap](WIRE_GAP.md) asks for bounded depth and linear
size on every minor relative to its current size.

Every reduction uses a labelled minor. Give contracted elements public
keys before the real input, deleted elements public keys after it and
break ties consistently. Greedy on the middle segment then makes exactly
the decisions of greedy on the minor, since the early winners span the
contracted set. One call suffices and dummy comparisons cost nothing.

## The trees

Take two perfect binary trees with p = 2^h leaves each. Assign every
internal node a distinct leaf of the opposite tree. Draw an arrow from
that leaf to every descendant leaf of the node. Let P be the undirected
adjacency matrix, counting mutual arrows **once**. Replace each entry
by a constant two-by-two block to obtain A. Use [I | T] with T = I + A,
a total of 8p labels. Adding Ax changes neither parity within any leaf
pair, so applying T twice gives the identity.

There is an easy first step even for arbitrary weights. The parity at
leaf i detects precisely the four labels there. Its cheapest label must
win. After contracting all these winners, the remaining coordinates
can be taken to be the pair sums uᵢ (vectors with both bits set at i).
Indeed the winners project to the unit basis under parity, so the even
subspace represents the quotient. Add the local winner to each other
label to move it into that subspace. The resulting triple is

    uᵢ,  Pᵢ,  uᵢ + Pᵢ

in some order, where Pᵢ is column i in the pair-sum basis. This follows
by translating the four corners 0, uᵢ, Pᵢ, uᵢ+Pᵢ by any corner, even
with coincidences. The last of the triple loses by dependence.

**Even fixing half the decisions in advance suffices for universality
among sparse presentations.** Put the first identity at every leaf
early and the second T label late. This leaves [I | P]. Since P is
bipartite, the middle splits into two independent problems on opposite
rectangular blocks, transposes of each other. We need only one block.

## Trees encode sparse matrices (1 implies 3)

Index each one of M by an edge f = (i,j). Give it an auxiliary row
u_f and column v_f. We will realise the following submatrix between
left leaves (rows i and u_f) and right leaves (columns j and v_f).

    [ 0  B ]       B[i,f] = [i is the row of f]
    [ C  I ]       C[f,j] = [j is the column of f]

Then BC = M. Contract identity labels outside the selected rows and
delete unwanted nonidentity columns. Contract the v_f columns and delete
the auxiliary identity labels. Indeed the map (x,z) ↦ x+Bz has kernel
exactly the span of (Bz,z), and sends (0,Cy) to My while preserving
the real identities. The same submatrix occurs directly in T using
one coordinate per selected leaf.

Here is the placement. Round each requested width up to a power of two.

* For each j allocate a left subtree of width max(2, degree j). Place
  its incident u_f inside. Assign this node to leaf j on the right.
* For each i allocate a right subtree of width max(4, 2 degree i).
  Place its incident v_f inside, each with an unused sibling. Assign
  the whole node to i and the parent of each v_f to u_f.
* Assign to each v_f a private left sibling pair containing no selected
  row. Place the real leaves i and j outside the allocated subtrees
  on their respective sides.

Pack disjoint blocks largest first, so every start is aligned. The left
uses at most 2c+4e+r leaves including private pairs, the right at most
4r+4e+c. Round the larger requirement up to a power of two, at least
one, giving p ≤ 8 max(1,r+c+e). Complete the injections arbitrarily.
There is one more leaf than internal nodes on each side. Every selected
leaf already has its assignment, so completion cannot change a selected
entry. The arrows from j give C, those from i give B, and those from
u_f give the auxiliary identity.

## The union costs linear size (4 implies 1)

Compute pair parities. Sum them up each tree by XOR to evaluate all
outgoing neighbourhoods. For the transpose, put each source parity
at its assigned node and accumulate XOR down root-to-leaf paths.
Adding these two answers cancels mutual arrows. Add back the other
endpoint's parity at each end of each mutual pair, broadcast to both
coordinates and add the input.

Why are there few corrections? Charge each mutual pair to the larger
of the two assigned subtrees, breaking ties publicly. A node of height
b receives at most b charges. The partner's node must be an ancestor
of the first source leaf, of height 1 through b, and each such node
has one owner. Thus each half receives at most

    Σ_{b=1}^h b p/2^b = 2p − h − 2

charges. This gives O(p) wires including all corrections.

## Circuits give degree three (2 implies 4)

Compute the transpose on r inputs by reversing the wires and summing
at each vertex. Each coefficient is the parity of the number of paths,
which reversal preserves. Use separate output copies, binary XOR trees
and copy trees to keep both fan-in and fan-out at most two. Drop unused
gates. This takes O(r+c+w) vertices including isolated inputs and zero
outputs.

Give every signal a unit coordinate. Take all unit columns, plus one
relation column per noninput signal z, equal to its unit plus the units
of its predecessors. Each column of the relation matrix has at most
three ones and each row occurs in its own equation at most once and
in at most two later equations. Contract all relations. In topological
order they eliminate exactly the noninputs, leaving every signal equal
to its linear form on the inputs. Retain the input and output units and
delete other units. The output forms are exactly the columns of M.

Finally 3 implies 2 since e ≤ 3c.

## Checks

[Lean](../../LinearMatroid/TreeEmbedding.lean) proves the parity and involution
identities, kernel and elimination equations, union correction bit and
size arithmetic. The placements, circuit constructions and matroid
reductions are written proofs. Run `python3 -B scripts/check_tree_embedding.py`
for all 689 binary matrices with each dimension from zero through three,
384,839 greedy scans and 100 further seeded rectangular cases. This
checks the direct submatrix route through T.

[Large minors can retain the whole description](../adaptive-tests/MINOR_RECTANGLE.md), even on inputs where selection and repair suffice.

[Private triangles](../graphic/TRIPLE_BOUNDARY.md) retain the equivalence at arbitrarily large fixed separation between degree-three rows.
