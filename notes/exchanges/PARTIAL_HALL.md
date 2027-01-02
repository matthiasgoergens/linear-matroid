# A partial winner certificate does not suffice for the matching

[Full answer matching](HALL_DELAY.md) holds when the first winners have no induced 2+2 in their answer order.

In the [one-sided question](ANSWER_ROWS.md#A-six-label-obstruction-to-a-matching)
we know a basis G and can use every comparison forced by G. Can we
get by with a partial order A extending the public comparisons P
that guarantees all the winners in the Hall test S? Assume they all
lose in the second order p with basis H. Seek distinct partners in H
for them, requiring each pair to be a possible exchange under P,
forced in one direction by A and reversed by p.

**No.** Even if we may use every partner of every element in S
collectively, there need not be |S| different partners. This
example does not refute the full answer conjecture.

## Eight columns

Use the following columns over the field of three elements, indexed
from zero.

    label     0 1 2 3 4 5 6 7
              1 0 1 0 1 1 0 1
              0 1 2 0 1 0 0 1
              0 0 0 1 1 1 0 2
              0 0 0 0 0 0 1 1

Let P consist of 0 < 1, 2 < 3 and 4 < 5 < 6. Set p to index
order. Its greedy basis is H = {0,1,3,6}.

Take A to add 4 < 0, 7 < 0 and 7 < 2, closing transitively.
This guarantees S = {4,7}. Indeed the largest possible prefixes
of 4 and 7 are respectively {2,3,7} and {4,5,6}. Each has rank
three and rises to four on adding its target.

For 4, the forced comparisons reversed by p against H are with
0 and 1. For 7 they are with 0,1,3. The table below shows the
number of P-ideals making the pair available and the number on
which they become parallel nonloops.

    pair    available    exchange
    4,0         6            2
    4,1         6            0
    7,0        12            1
    7,1        12            0
    7,3        12            0

So both have the same sole partner, 0. Direct sums give a loss
of one partner per copy. The distinction between knowing S and
knowing G is substantive. The 252 extensions of A give six bases.
For **each** of those six, using the comparisons forced by its
whole answer under P gives a matching of all G−H into H.

## Checking and searching

[PartialHall.lean](../../LinearMatroid/PartialHall.lean) uses three
bits per subset rank in a packed table, with bit i of the subset
mask naming label i. Lean's kernel checks the zero rank, unit
increments and all elementary submodularity squares, the guaranteed
wins over all allowed subsets, the second answer and the two partner
lists. [Independent enumeration](../../scripts/check_partial_hall.py)
checks the table against ternary spans, uses adjacent swaps instead
of rank squares to find exchanges and checks the six full cells.

The [search](../../scripts/search_partial_hall.py) uses Z3. Relabel
so p is index order. We may take P to be exactly the intersection
of A with p. This only removes possible exchanges, and any order
giving the original first basis and extending A is still allowed.
In the full case, taking A to be the first answer order preserves
that answer order after strengthening P.

Choose S and a subset X of H with |S|+|X| greater than the rank.
Forbid every admissible edge from S to X. This is precisely a Hall
failure, by taking X to be the non-neighbours in H. Use the rank
increment over the largest allowed prefix to require a winner and
over the smallest prefix to require a loser. The optional full
mode requires a fixed answer on all A-extensions. In that mode a
solution also refutes the full question, since the true answer order
is contained in A.

The unrestricted seven-label partial search returned unsatisfiable
with Z3 5.5.0. This is solver evidence only. The eight-label full
search timed out in an exploratory encoding. The theorem above
relies only on the explicit example.
