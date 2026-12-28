# Comparisons that charge genuine mistakes at either end

[Fractional probes](FRACTIONAL_PROBES.md) give weight at least m/2
for every sample size and prove the approximate menu theorem.

Two candidate bases A,B differ by d exchanges. Suppose we know the
order of **one side** A−B. Can we name many comparisons such that
either answer counts against a candidate, with no double charging?

**Yes.** There is a fixed batch of more than d/10 comparisons for
d > 0. Each compares a distinct x in B−A with a label y in A−B.
The y's may repeat. Simultaneously on every strict order extending
the known order, with G its minimum basis,

    number with x cheaper than y ≤ |G − A|,
    number with y cheaper than x ≤ |G − B|.                     (1)

The labels are chosen before seeing any replies. There is no
randomness and no weight arithmetic. The guarantee concerns counts.
The x in a particular successful comparison need not itself win.

The more useful question for [approximate menus](MOVING_MENU.md)
is what happens if we know the order on just m members of A−B.
For 1 ≤ m ≤ d we can guarantee at least

    m² / (100 d ln(ed/m))                                     (2)

probes, all anchored on those m labels. An Ω(m) bound
would give the menu result below with unit probes. The quadratic loss
is in our counting argument. We have no example forcing it.

## Two local tests

Contract A ∩ B and delete everything outside A ∪ B. By
[local completion](LOCAL_LIST.md#the-best-completion-of-a-local-order)
neither distance to the optimum increases. Work henceforth on
disjoint bases A,B of rank d in this minor. Let Y = (y₁,…,yₘ)
be the ordered anchors, Pᵢ the first i, and Z = A−Y.

Pick an arbitrary reserve R ⊆ B. For x in B−R let

    t(x) = first i with x spanned by R ∪ Pᵢ, or m+1 if none.

Since B is independent, t is positive. With Z contracted, run a
synthetic greedy scan on Y and B−R, putting each x just before
y at position t(x), or last for m+1. Break ties publicly.
Let J be the accepted members of B−R. None is last since A spans.
Ask x versus y at t(x) for every x in J.

**Cheap replies.** Delete all unprobed outsiders and all x with
dear replies from the synthetic scan. Every retained x still wins.
Move the retained x's to their true slots. No anchor that lost can
now win, since its predecessor set only grows. These x's may reorder,
but the rank stays m. Thus the number of winning outsiders is at
least the number of cheap replies. Apply local completion to A
on the anchors and these outsiders, with Z contracted.

**Dear replies.** Force B−J, which contains R, and allow the anchors.
Each dear x is spanned by forced labels and cheaper anchors, so loses.
Apply local completion at B on Y ∪ J. This proves (1).

## A short description of the reserve when the batch is small

Choose R to maximise |J| by free structural search. To bound this
maximum we give an injective description of **every** R.

First send J. For each x in B−J compute

    a(x) = first i ≥ 0 with x spanned by Z ∪ J ∪ Pᵢ.

This exists since A spans. Process B−J by increasing a, breaking
ties publicly. Let D be the part of R already decoded. At x test
whether x raises rank over Q = D ∪ P at position a(x).

* If it does not, x must belong to R. Indeed if x were outside R,
  it would have been rejected in the synthetic scan. At rejection
  it was already spanned by Z, earlier accepted probes and the
  first t(x)−1 anchors. Hence a(x) < t(x), contradicting span by Q.
* Otherwise call this a free bit and reveal whether x belongs to R.
  Put the positive free bits in H.

The number of positive free bits is at most d−m+|J|. Track

    r(Q ∪ Z ∪ J) − r(Q).

It starts at most |Z|+|J| and never increases as Q grows, by
submodularity. Each positive free bit reduces it by one, by the
definition of a(x). Thus J,H suffice to reconstruct R. Crucially
the decoder does not need the times t, or even the order in which
the probes won.

When m = d we have |H| ≤ |J|. If all batches had size at most d/10,
there would be at most

    (Σ over j ≤ d/10 of binom(d,j))² ≤ exp(2d H(1/10)) < 2^d

descriptions, where H is binary entropy in nats. The binomial bound
follows by weighting each set by its probability under independent
1/10 coins. This proves the first theorem.

## Shorter anchor lists

For m ≥ 2 restrict to reserves omitting exactly b = floor(m/2)
elements of B. Given J of size j, there are exactly b−j negative
free bits, since every nonreserve outside J has a free bit. There
are at most d−m+j positive free bits. Thus there are at most
N = d−m+b free bits. Pad their stream with positive bits and
encode the negative positions. The decoder stops after processing
all labels. If every batch has size at most h ≤ b, then

    binom(d,b) ≤ Σ over j ≤ h of binom(d,j) binom(N,b−j)
               ≤ binom(N,b) exp(2h ln(ed/h)).

For the last step extend a (b−j)-set to a b-set and mark the j
added positions. Sum using the usual bound (ed/h)^h on the number
of subsets of size at most h, interpreted as one for h = 0.
But binom(N,b)/binom(d,b) ≤ exp(−b(m−b)/d) ≤ exp(−m²/(5d)).
Taking h = m²/(100dL) with L = ln(ed/m) gives a contradiction
since ln(ed/h) = ln 100 + 2L−1 + ln L ≤ 8L.
For m = 1 use b = 1. A zero batch for every reserve would require
d ≤ d−1 by the same free-bit count.

## Why the linear version would matter

Suppose the guarantee were cm probes for a fixed c > 0. Take a list
of L bases and retain all whose true exchange distance is at most k.
Here is how to narrow the list deterministically with linear comparisons
when k + ln(2L) = O(n/log(2n)).

Choose and sort a [common sample](MOVING_MENU.md#choose-the-sample-before-seeing-the-order)
of size s, hitting both directed differences of every far pair in
Ω(sd/n) places by the same lower tail and union bound. For a fixed
target diameter εn in exchanges, take s a sufficiently large constant
times n/log(2n), handling bounded small sizes by sorting. For each
far pair form a fixed packing of at least h = Ω(cεs) probes.
Choose s so h ≥ 4k+2 and h ≥ ln(2L). Keep only h per pair.

Drop a centre as soon as it takes more than k charges **within one
pair**. Start every live far pair with 2^(2k) tickets, halving its
tickets whenever a probe is resolved. Each live pair has at least
h−2k remaining probes, with distinct outside endpoints within the
pair. Some endpoint receives at least h/(2n) of total ticket weight.
Compare it to the weighted median requested anchor. Either reply
resolves at least half this weight using transitivity along the sorted
sample. Thus total weight falls by a factor at most 1−h/(8n) per
step. It starts at most L² 2^(2k) and stays integral, so O(n) steps
suffice. This argument also applies to any actual packing lower bound
with the stated h. Bound (2) alone falls short for sparse samples.

## Checks

[Lean](../../LinearMatroid/ProbePacking.lean) checks the rank budget
along the decoding scan, the span and decoding implications, and
persistence of an anchor win. The packing construction, combinatorial
count and comparison algorithm are written proofs.

[Finite check](../../scripts/check_probe_packing.py) enumerates 23,520
choices of disjoint ordered bases and nonempty anchor subsets on
labelled six-element binary rank-three matroids. It verifies both
charges and reconstructs all 188,160 reserves. With three anchors
the largest batch always contained at least two probes.
