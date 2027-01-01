# More votes can reinforce the wrong answer

For [adaptive row voting](../repair/ROW_VOTE.md), dropping equal
frequencies while keeping uniform row sampling fails even for
loopless rank-one rows. With m keys and minority mass k = Θ(m),
**any odd number of passes** can give Ω(m log m) expected wrong
occurrence bits. Each pass draws uniformly, committing fresh
decisions and forcing the old ones as usual. This concerns that
specific rule. [Changing the sampling schedule](../repair/IRREGULAR_VOTE.md)
escapes it.

## Sources and lines

Take J a large multiple of eight, h = 2^J, P = 8192 Jh.
Use N = P³ sources indexed by grid points (x,y) with
0 ≤ x < P and 0 ≤ y < P². At each source i create a key Aᵢ,
keys Bᵢⱼ for 1 ≤ j ≤ h and two private blockers. Put each blocker
in its own pair row with Aᵢ. Add one source row containing Aᵢ,
all its B keys and one private fallback.

For each (j,t), 1 ≤ t ≤ J, take a different integer slope a
in [0,P). Partition sources by y−ax modulo P². Each line has
P points. Split each line into groups of sizes between 4096 Jj
and 8192 Jj, merging a final short piece. For each group add a
row containing the keys Bᵢⱼ of its members and a private key C.
Call these line rows. Any two points share at most one line row.
Indeed two distinct slopes would make P² divide the product of
their difference and the horizontal displacement, of absolute
value less than P². Equal horizontal coordinates then force the
points to coincide.

All rows select their earliest key. Put blockers and C keys
first, then A, then B by increasing j, then fallbacks. Thus only
A keys are split, each winning once and losing twice. Initially
k = N. There are Θ(Nh) keys, since there are O(N log h) line
rows.

## How a private winner loses

The first appearances of rows in one pass are in uniform order,
so give them independent uniform clocks in [0,1]. Every line row
makes its fresh B keys lose, since its private C is fresh or a
previously committed winner already blocks the row. At a source
clock T, if a blocker pair was earlier, A has been committed out.
The first still fresh B there wins, ahead of the fallback.

Take 2^(J/8) ≤ j < 2^(J/4). Condition a particular line row
for j to have clock above 1/4. At any source on it, ask for

* T with (1−T)^J between 1/(4j) and 1/(2j),
* the first designated blocker pair before T,
* all other j-lines at that source after T,
* at least one earlier line for each smaller index at that source.

The interval for T lies in [1/16,1/4] for large J, since
(15/16)^8 > 1/2 and (3/4)^4 < 1/2. It has length at least
1/(4J), by the derivative bound 2J/(3j) there and the change
1/(4j). Conditional on T in it, the remaining three events
involve disjoint clocks. Their probabilities are at least
1/16, 1/(4j), and 1/2 respectively, the last by a union bound.
Thus the probability is at least 1/(512 Jj).

These events at different sources on our chosen line are
independent given the clock restriction. They involve disjoint
other rows by the grid property. One success commits a winning B
before the line arrives, forcing its private C out. With at least
4096 Jj sources this gives unconditional failure probability at
least (3/4)(1−exp(−8)) > 2/3. Even a majority of many repetitions
fails with probability at least 1/3, since a correct majority
allows at most half the votes wrong.

There are at least N/(8192 j) such line rows at index j.
The indicated harmonic sum is Ω(J). Thus expected errors on
C alone are Ω(NJ).

## Make the minority mass linear in the key count

Replicate each row h times. First appearances of the original
row types still have a uniform permutation, and repeat visits
cannot change any committed key. To keep all rows distinct append
a different subset of J shared dummy keys to each replica within
a type, with dummies ordered last. On first arrival each type
has a fresh private fallback, blocker or C. A winner is therefore
committed in the row, possibly one already forced in. All dummy
decisions remain losers on this and subsequent arrivals. The
same analysis applies. Now m = Θ(Nh), k = Nh, and the expected
errors are Ω(NhJ) = Ω(m log m).

[Lean](../../LinearMatroid/IrregularVote.lean) checks the grid
product argument, probability multiplication and majority bound.
The construction and independence proof are written.
