# Choosing one almost true matching takes a tower of tests

Can we drop the structural restriction from
[choosing an order promise](RARE_INSERTION.md)? The proposed
generalisation would solve arbitrary matroids by listing the
fundamental exchanges at every candidate basis.

**No.** There are arbitrarily large n and public menus of at most
2^n directed perfect matchings with the following properties.

* Exactly one entry is true on each input in the promise. Even
  allowing n/16 wrong arrows, no other entry qualifies.
* Choosing a listed entry with at most n/16 wrong arrows with
  probability at least 2/3 requires Ω(n log* n) expected comparisons
  on some promised input. All comparisons between labels are allowed.
  No certificate is requested. For matchings the number of wrong
  arrows equals the minimum number of labels to erase.
* On the very same inputs **every fixed matroid** can be optimised
  in expected O(n) comparisons. Even finding the true matching on
  this family costs only O(n log* n) comparisons.

The bound also rules out expected error at most n/48 by Markov's
inequality. The previous [matching advice](MATCHING_ADVICE.md)
obstruction had the algorithm prepare for a question revealed later.
Here the algorithm chooses its own answer from the outset.

The construction combines the independent levels of
[level replay](LEVEL_REPLAY.md) with the short-test argument of
[planted splits](PLANTED_SPLIT.md). The new ingredient is a way
for one matching of **disjoint pairs** to check all scales within
a sibling permutation at once.

## Independent levels

Start with singleton packets. At a level with packets of size s
group them publicly into parents with b = 2^s children each.
Permute each sibling list and concatenate whole children. The next
size is sb. Stop after h levels at one root of size n, so h = Θ(log* n).
Consider sufficiently large h and write n = 32p with p even.

Under the null distribution every sibling permutation is independent
and uniform. A level word specifies the permutations of all parents
at that level. Each comparison depends on just **one** word, the
level of the lowest common ancestor. This remains true when all
comparison choices are adaptive.

## A disjoint check of a level word

For any proposed word W, we build a directed perfect matching M(W).
It is true whenever the word is W. For a fresh uniform word U,

    Pr[at most 2p wrong arrows of M(W) on U] ≤ 2^(−4p).         (1)

Inside each parent put the b children in proposed order. Recursively
halve that list down to singletons. At a split with k children on
each side choose a perfect matching between the halves, directed
left to right. Each child participates in exactly one pair at each
of its s depths. Give these depths distinct physical labels inside
the child by public ID. Across the parent we therefore have an
ordinary matching on its labels. Across all parents this uses every
label exactly once. No internal weight ranks are needed.

For the proof draw each split matching independently and uniformly.
For a uniform test permutation, the internal orders of two halves
are independent uniform and their interleaving is an independent
uniform balanced word. Recurse to generate all the interleavings.

Fix the two internal orders and everything below the split.
On the 2k test positions we now see a uniform balanced word and
a uniform matching across its two colours. Equivalently this is
a uniform **undirected** pairing of the positions with an independent
fair choice of direction on each pair. Indeed every word and
compatible matching determines just such a directed pairing, and
conversely the tails specify the word. Each possibility has the
same probability. Thus the number of wrong arrows is binomial
(k,1/2) even conditional on everything below. We only need the count.
The error bits indexed by child ID need not be independent.

Summing over splits and parents gives X distributed as binomial
(16p,1/2). Consequently

    Pr[X ≤ 2p] ≤ 2^(2p) E 2^(−X)
                = 2^(2p) (3/4)^(16p) ≤ 2^(−4p).

Average over the auxiliary matchings and then **fix** one choice
attaining (1) for each W. Use public enumeration to break ties.
The chosen check depends on W alone. It is important to use the
same fixed rule even for words that never enter the menu.

## Hide the successful level

For each level independently draw a list of 2^p uniform words.
Publish the corresponding matchings as one menu. There are at most
h 2^p ≤ 2^n entries. We can fix lists having both properties below.

1. At a given level the check of any list entry has more than 2p
   errors on every *other* entry's word. By (1) the probability of
   any failure is at most h 2^(2p) 2^(−4p).
2. Set t = p/2. Every Boolean comparison tree of depth at most t
   on one level has acceptance probability on the uniform list
   within 1/64 of its probability on a uniform word. For a fixed
   tree the probability of failure is at most
   2 exp(−2·2^p/64²) by the bounded independent sample tail bound.
   The logarithm of the number of padded trees per level is
   O(2^t log n), since each internal node names two labels.
   A union bound suffices, including trees designed after publication.

Choose J uniformly from the h levels. At J use a uniform list entry.
At every other level use the original independent uniform word.
Except with probability at most h 2^p 2^(−4p) all other levels
have no entry with at most 2p errors. Condition the input distribution
on this good event to obtain the stated unique promise. We bound
success before conditioning first.

## Counting comparisons even with adaptive stopping

Cap an algorithm at D = floor(ht/8) comparisons. Complete its tree
arbitrarily off promise and on timeout. Fix its coins. For each
level j test whether the algorithm either touches that level at
least t times or names an entry from it. Fix all other words.
Simulate their queries for free and accept at the t-th touch.
This is a depth-at-most-t test on word j. Hence its acceptance
probability when j is planted exceeds its null probability by at
most 1/64. The outside has identical law in both experiments.

On one null run at most D/t levels receive t touches, and at most
one more is named. Averaging over j gives

    Pr[capped algorithm names J] ≤ D/(ht) + 1/h + 1/64.

This also holds after restoring all coins. On the good event
success implies naming J. Dividing by the probability of that
event still leaves a bound below 1/3 for large h. A successful
uncapped algorithm must therefore exceed D comparisons with
probability at least 1/3 on the conditioned distribution, proving
the claim. There is no running-time assumption on null inputs.

## What the lower bound leaves open

Sorting one representative per child among siblings costs at most
n comparisons per level by balanced merges. This recovers the entire
order and gives the matching upper bound here. For basis optimisation,
[shuffle counts](../packets/SHUFFLE_COUNTS.md) handles **all**
sibling permutations on this public hierarchy in expected O(n)
comparisons, by solving for counts in each child. It need never
recognise the planted level.

The gap is relevant to our choice of intermediate problem. The menu
here only promises a successful entry on supported orders. Moreover
any two proposals at different levels can be simultaneously true on
some order, by installing both words. In contrast the fundamental
promises of distinct bases never intersect, and together they cover
**all** strict orders. In fact for distinct bases B,C and b in B−C,
some x in C−B can replace b in B and be replaced by b in C. The
fundamental circuit of b at C must meet the complement of the span
of B−b somewhere besides b. Thus the two promises explicitly require
opposite outcomes. Our construction cannot have this property.

A more precise next question is therefore to choose one close
promise when the menu partitions all orders and different entries
have directly conflicting tests. The general linear comparison
conjecture would follow from an O(n) bound for 2^n such entries
at sufficiently small fixed deletion error.

## Verification

[PlantedLevel.lean](../../LinearMatroid/PlantedLevel.lean) checks
the orientation bijection given the pairing of positions, the
Boolean word bound and the averaging step given uniform counts.
[PlantedSplit.lean](../../LinearMatroid/PlantedSplit.lean) already
checks the stopped-test reduction and counting with up to two
level touches per comparison. The hierarchy, probability laws,
existence of the lists and conditioning are written arguments.

[The exhaustive check](../../scripts/check_planted_level.py) tests
the matching property and full binomial histogram for 2, 4 and 8
children. At eight children this uses 96 matching choices and all
40,320 test orders. The near-agreement counts vary from 47 to 222,
illustrating why the proof averages before fixing a matching.

[Total partitions](LEVEL_PARTITION.md) shows that even identifying
the level by adaptive calls to a basis oracle takes Ω(log* n) calls.
