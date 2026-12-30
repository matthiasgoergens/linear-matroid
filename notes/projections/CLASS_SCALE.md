# One threshold per label inside a dense flat

[Discounted records](RECORD_SCAN.md) remove the colour bill entirely, including for sparse classes.

[Using the first hit](FIRST_HIT.md) removes the colour bill with enough witnesses and bounds fixed priority scans on sparse classes.

A proper flat can contain almost every outsider and still be cheap
to handle. In the [gap flag test](GAP_FLAGS.md) we can count
**parallel classes instead of labels** in the early flat, with an
extra description cost depending on how these classes formed.

The trick is to give up on identifying the cheapest member. We
want a representative that was already interchangeable with it
at the time it arrived. The representative itself can be very
expensive.

## A class grows through the winning rows

Use a sampled plan as in [gap flags](GAP_FLAGS.md#throw-away-the-winning-rows-for-training).
Minimise, breaking ties publicly. In projection Q with row basis T
guess its winning rows W. Let J be the d = |T|−|W| winning outsiders.
Analyse the correct guess. Write N = Q/W and list W in increasing
price. Let P_t be its first t labels and t(y) the count cheaper
than y.

Take a nonloop parallel class C of outsiders in N. Every member
is still a nonloop after contracting any P_t. Let C_t(y) be the
class of y within C after contracting P_t. These partitions coarsen
with t, giving a tree with root C. Use one node per distinct set.
All this is free given the plan and sorted sample.

Let j be the cheapest member of C, and put V = C_{t(j)}(j).
Then for every y in C,

    V ⊆ C_{t(y)}(y).                                           (1)

Indeed j and y are parallel after contracting W. The rows of W
dearer than y are independent over P_{t(y)} ∪ {j,y}, since the
greedy prefix through y spans that set and those later rows win.
Thus j and y are already parallel after contracting P_{t(y)}, by
[projection lifting](../../LinearMatroid/ProjectionLift.lean).
Coarsening gives (1). This works whether or not j wins.

For a class containing a member of J, j is that member. Any
z in V can replace j as a seed. At the price of j, the rows
P_{t(j)} and z already span j. Do this for all winning classes.
Every outsider is now spanned by the seeds and its cheaper W rows,
by substitution into the true greedy certificate. This is enough
for validation even if none of the seeds wins.

## A single guess and a single scan

Colour the tree by integers nondecreasing towards the root. Require
each node U to have a pointer to a member lying in every descendant
of the same colour, including U itself. Two constructions work.

* Colour by floor(log₂ |U|). Two same-colour descendants of U
  cannot be disjoint since each has more than half its size.
  Point into the smallest such descendant.
* Use the Strahler number, beginning at zero at the leaves. Take
  the largest child colour, incrementing it if at least two children
  attain the maximum. Inherit the pointer of the unique maximum
  child when there is one, and otherwise point anywhere in the node.
  A node of colour a contains at least 2^a labels by induction.
  Even an arbitrarily long sequence of mergers adding singletons
  can have root colour one.

Guess just the colour a of V. For each y find the largest t with
colour(C_t(y)) ≤ a. If none exists, ignore y. Otherwise ask
whether t(y) ≤ t, using the next W row or a free yes at the end.

The cheapest j passes. For **any** passing y, (1) implies that
C_t(y) contains V, so its colour is exactly a and its pointer
belongs to V. Stop testing the class on the first hit. There is
one positive transition per class regardless of the scan order.

## Screening plans

Put ℓ = ceil(log₂(2n)), p = K/ℓ and m = pn, using the overflow
and small-size conventions in the [release screen](RELEASE_SCREEN.md).
Assume exp(O(m)) sampled plans including guesses of W, with
references fixed before sampling as there. Use a final sentinel
gap after W and let Y_i denote all outsiders through gap i.
Ignore rank zero, which needs no seeds.

Choose the **last** gap i contributing rank to N. Let s count
distinct nonloop parallel classes of N represented in Y_{i−1}.
For each j in J before gap i let a_j be its class guess above.
For a fixed A allow plans satisfying

    s + Σ_{early j} log₂(2+a_j) ≤ A m.                         (2)

If V* is the best |W| on such plans (zero on overflow or an empty
menu), expected O(n) comparisons certify at least

    E[V*]/p − εn

actual winners in expectation, taking K sufficiently large. All
structural computation is free. In particular (2) holds for a
uniform simplification with bounded class colours, regardless of
the multiplicities or the number of winning gaps.

Here is the implementation.

1. Try all last-gap indices. For each class, find out if any
   member precedes gap i. Use one threshold per outsider, stopping
   in its class on a hit. Discard paths exceeding A m hits.
2. Guess the subset of hit classes containing early winners and
   their colours. The subset needs at most A m bits. A self-delimiting
   code for a+1 takes O(log₂(2+a)) bits by writing the binary length
   in unary followed by the digits. Run the single scan above,
   keeping one seed per guessed class. Reject missing seeds and
   more than d guessed classes.
3. Extend the seeds to rank d in N by scanning Y_i. At each
   independent candidate test its price against the end of the
   gap. Reject failure to span. The early seeds span exactly the
   early outsider winners in N, so every new addition on the
   genuine path comes from gap i. To check the lift in Q, first
   replace the early seeds by the actual early winners. The new
   additions and these early winners form a basis in Y_i, so
   [the prefix lift](GAP_FLAGS.md#throw-away-the-winning-rows-for-training)
   gives coverage at the end of gap i. Now substitute the early
   seeds back using their own earlier prefixes. Earlier gaps were
   already covered. After i no new outsider wins.
4. Run the usual [validation pass](RELEASE_GAPS.md#simultaneous-learning-and-validation)
   with these d seeds, charging validation hits and skips.
   The genuine path adds no seeds. All paths give valid lower
   bounds regardless of the guesses.

Each scan is a [branching threshold scan](ORDERED_RELEASE.md#branch-on-comparisons-we-did-not-make)
with O(m) positive transitions on every path, imposing explicit
caps also on inconsistent guesses. In step 3 append provisionally
even on guessed yes answers, only on nonblank independent tests.
There are O(m) skips per path, hence exp(O(m)) paths after any
scan. Reset weights at each step and choose the skip constant for
the resulting menu. Only validation skips reduce the score.
The [same-sample estimate](RELEASE_SCREEN.md#cashing-out) proves
the claim.

Alternatively guess the winning classes directly from the total u
nonloop classes at cost log₂ binom(u,d) bits. This can replace s
in (2). Run the class scan on all d and omit the extension step.

## Beyond a single dense prefix

The test can be repeated for any fixed number of stages. Guess
cut gaps. Between the previous cut and the next, use steps 1–2
on classes in the current contraction represented **before** the
next cut gap. At the cut itself extend to the guessed cumulative
rank using the same scan as step 3, stopping there. In step 1
old outsiders are loops and need no lower threshold. In step 2
the clock for the remaining rows starts after the previous cut.

More explicitly, after a cut contract the W rows before the cut
gap and the representatives acquired so far, leaving the next
W row free. On the good path this set spans exactly the true
prefix flat in Q. Indeed representatives of earlier winners
also lie in the span of those winners and the earlier W rows,
by parallelism in both directions. The cut-gap additions are
a basis extension up to that gap. Both containments follow by
the prefix lift, just as in step 3. Thus every earlier outsider
is a loop, and continuation has exactly the original later
winners. The new projected N is the old N contracted by the
outsider prefix. Repeat until all d directions have been acquired.
A sum of bills (2) of O(m) suffices. Even if every cut reveals
an enormous flat, only the distinct directions strictly between
cuts enter the first term.

## Size of the colour bill

For d > 0 the classes of the winners are disjoint. By the Strahler
bound and concavity the colour sum is at most

    d log₂(2 + log₂(n/d)).

Thus with s = O(m) it suffices that d = O(n/(ℓ log₂(2+log₂ ℓ))).
This replaces the log₂(2ℓ) factor for
[naming arbitrary winners](RELEASE_SCREEN.md#competing-with-actual-losses)
by a doubly logarithmic factor in ℓ. Bounded colours remove it
completely. These are conditions on the actual sampled projections.
They do not guarantee a useful reference or handle all matroids.

## A limit on rules accepting any positive test

The logarithm of the number of colours really can be necessary
for a specific primitive. Fix a menu of rules **before learning
outsider prices**. A rule supplies a collection of tests per class.
Each tests one label against one W threshold and has a fixed
representative to use on success. Require at least one positive
test and require **every** positive test to give a valid substitute
in V. Permit arbitrary many tests. The best rule may be chosen in
hindsight.

Use a binary vector space with h winning unit rows and d more unit
rows, one per class. Class j consists of the 2^h outsiders formed
by adding every binary word on the first h coordinates to unit
h+j. The winning rows arrive in bit order, least significant first.
The last d rows arrive after all outsiders. Contracting the first
t winning rows identifies words differing only in their low t bits.
Thus each class has a complete binary tree of height h.

Independently in each class choose a node V by uniform depth and
then uniformly within that depth. Place each word y at the earliest
slot t for which C_t(y) contains V. Break ties publicly. The first
h rows really win. At every slot all words seen in a class agree
on the uncontracted bits, so over the preceding rows they contribute
one independent class direction and cannot span the next unit.
The cheapest word's cluster is V. The classes share all h rows.

A test at slot t succeeds exactly when V ⊆ C_t(y). If a rule works
at a node, choose any successful test there. It fires throughout
that subtree. Hence every descendant at which the rule works must
contain the same fixed representative. Under a maximal working node
all working nodes therefore lie on a single path. Conditional on
a uniform leaf below this node, the expected number of working
ancestors within the subtree is at most 1+1/2+1/4+… < 2. Maximal
working nodes are disjoint. Dividing by h+1 gives success probability
at most 2/(h+1) in one class. Each fixed rule works in all d classes
with probability at most (2/(h+1))^d, so a covering menu needs at
least ((h+1)/2)^d entries.

This matches the Strahler guess to within one bit per class.
It says nothing against exploiting the order of hits, combining
several replies or spending comparisons to prepare the menu.

[Lean](../../LinearMatroid/ClassScale.lean) verifies the local
containment, surrogate substitution, and binary merge-tree colour
and pointer lemmas. The simultaneous algorithm, staged version
and lower bound are written proofs. [Checks](../../scripts/check_class_scale.py)
test every positive pointer on small binary examples and the
balanced construction through height five.
