# Charging distinct winners above the partners

[Independent representatives](HALL_PREREQ.md) bound the cost of skipped labels by rank instead of a successor count.

The [one-sided matching question](HALL_DELAY.md) asks for distinct
partners. Here is a relaxation valid for all matroids. Allow a
partner to pass its charge forward in the second answer order.
Then there are always enough distinct winners to receive the charges.

A second version uses only the public transcript. It pays for
**predicted winners** above the exceptional labels, even if moving
the exceptions later would change the predicted basis. Unresolved
row forecasts can still be charged at unit cost.

## Passing charges forward

Minimise. Fix public comparisons P, first answer order A with basis
G and second order p with basis H. For y in G−H a partner is an x
in H with y before x in A, x before y in p and a possible exchange
under P. Write N(S) for the union of the partner sets of S.

Form B by closing the following comparisons transitively.

* P and the fundamental comparisons at H.
* For y in G−H and x in H that can exchange under P, include y before
  x if it holds in both A and p.

This is consistent since p respects it. Write ↑ for weak upward
closure, including the starting labels.

**Theorem.** For every S contained in G−H,

    |S| ≤ |H ∩ ↑B N(S)|.

Thus by Hall we can assign each missed winner y a distinct winner
of H equal to or above some partner of y in B. Only the endpoints
must be distinct. A strict descendant need not itself be a partner.
In an individual Hall test the second bullet need only use y in S.

In particular the ordinary matching holds if the partners have no
strict winner successors. If each partner has at most d winners
weakly above it, one gets a matching with capacity d at the partners.
More precisely the ordinary matching defect is at most the maximum
over tests of the number of *additional* winners reached.

### Proof

Take any B-extension r. Its answer is H. A partner found using r
remains a partner for p by the second bullet.

Use any first order q extending A. For a missed y its
[dot](EXCHANGE_COVER.md) is the first x in r killing the rank
gain of y over the strict q-prefix of y. These x are distinct
winners of r. **By the time x is scanned, some partner of y has
appeared.** Indeed enlarge the starting prefix to U(y), the
complement of the weak A-upset of y. This still leaves y live since
it can win that late. Scanning through x still kills it. The first
trigger wins in r, comes before y in r and follows y in A since it
is outside U(y). The running P-ideal witnesses a possible exchange.

Now put the complement of ↑B N(S) first in r. No dot for S can lie
in that prefix by the preceding observation. This proves the count.
The argument uses one order per test. The [nested scan barrier](SCAN_BARRIER.md)
explains why requiring the dots themselves to be partners is costly.

## Changing the second answer

Let R be any transcript extending P that p respects. Fix an R-ideal
I. For S contained in G−H, assume that whenever y in S precedes
x in I under A and they can exchange under P, R puts y before x.
Then

    |S| ≤ |H − I|.                                             (1)

No answer comparisons at H are needed. More generally it suffices
that for each y in S, enlarging U(y) by the labels of I strictly
before y in the following order r leaves y live.

Stably move I to the front of p, obtaining r with basis H'.
No old winner in I is lost and no old loser outside I is promoted.
For a target still losing in r, its dot must be outside I. Otherwise
the preceding proof finds a trigger in I before y, impossible by
the hypothesis. A promoted target charges itself in I. These
charges are all distinct and avoid H ∩ I. There are exactly
|H'|−|H ∩ I| = |H−I| positions available.

Equivalently, transfer the charges back by the dot bijection between
H' and H. Each old winner in I is matched to itself since its new
prefix is contained in its old one. This gives the injection without
any subtraction of ranks.

## Row probes with skipped labels

Start with rows covering all possible P exchanges except edges
touching E. Run the [directed probes](DIRECTED_PROBES.md). Now
R is the final transcript, G the true answer and H **any** surviving
prediction. A is still the initial answer order for G. Suppose u
signed forecasts for G are unresolved. Then

    |G−H| ≤ u + |E ∩ (G−H)| + |H ∩ ↑R E|.                     (2)

In particular we can choose a prediction minimising the last term
using only the transcript. We can also apply the dual version with
the downward closure and predicted losers.

Take I outside ↑R E. Set aside the targets in E. For every other
target y scan I intersected with V(y), the complement of the weak
R-upset of y, from U(y). Use one common R-extension to order all
these scans. If y dies, the trigger x witnesses a possible exchange
under P and follows y in A. The two labels avoid E. It is possible
under R to put x before y by starting with the scanned ideal.
Hence the covering row's extreme forecast is unresolved.

As in the [signed row proof](ORIENTED_ROWS.md), distinct deaths use
distinct signed rows. A row hosted by y fixes its target. On a row
hosted by x, two targets would be P-comparable. For the later one
both starting and scanned ideals contain those for the earlier one,
and the starting ideal also contains the earlier target. Thus x is
already spanned at its turn by the earlier exchange square.

Remove these at most u targets. For every remaining y the labels of
I before y in the stable move are contained in I intersected with
V(y). Apply the live version of (1). This proves (2).

With εn unresolved forecasts the comparison cost is O_ε(n + rows).
Thus the [repair reduction](HALL_DELAY.md#skipping-difficult-comparisons)
would apply if the two exceptional terms had expected sum below
5n/64 by a fixed linear margin, with expected linear preparation and
row costs. Neither theorem bounds the spread universally. Even one
exception can precede a long list of winners. Reducing the charge
for shared predecessors remains open.

## Formal scope

[HallSpread.lean](../../LinearMatroid/HallSpread.lean) proves the
earlier trigger, the first Hall count, the stable move and the
injection in (1) under the settled-comparison hypothesis. The
second order is abstracted by its extension and reversal properties.
The Hall corollaries, live variant and row application are written
arguments.
