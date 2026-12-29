# Packing connected minors with a long circuit and a long cocircuit

**Theorem (written proof).** Fix k ≥ 2. Call a connected matroid a
witness if it has at most 2k+2 elements and contains both a circuit
and a cocircuit of size at least k+1. They may overlap. Suppose no
minor of M is a direct sum of t such witnesses, t ≥ 1. Then exact
minimum basis on M takes deterministic worst-case

    O_k(n log₂(2t))

weight comparisons. Structural computation is free. Break ties publicly.

This extends [path filtering](PATH_FILTER.md). Excluding a sum of
t circuits of size k+1 suffices, as does the dual condition, since
one can shorten a circuit by contraction or a cocircuit by deletion.
Even excluding the direct sum of a copies of the circuit and b copies
of its dual suffices with t=a+b. Use different witnesses for the two
purposes. For example the direct sum of arbitrarily many large circuits
and arbitrarily many large rank-one parallel classes has no witness
at all. All connected minors there have either rank or corank at most
one. The new condition is self-dual and minor closed.

## 1. What a fundamental graph gives us

Take any basis F and regard nonloop outsider supports N(y) as queries
on F. A connected induced subgraph with at most k+1 vertices per side
and a degree at least k on each side gives a witness. Contract F outside
the selected keys and restrict to the chosen vertices. The fundamental
graph restricts by lifting swaps. Its connectedness gives matroid
connectedness. The two high degrees give a large fundamental circuit
and cocircuit. Disjoint subgraphs with no cross edges give a direct
sum by the same projection, since the rank of their union is the sum
of the numbers of selected keys. Thus [total-error extrema](../batches/TOTAL_EXTREMA.md#application-to-incidence-graphs-with-stars-on-both-sides)
applies, including the result for successive extrema.

In particular, for the dearest support member b(y), we have a menu
of O_k(n log₂(2t)) bits with prices p(y) ≤ pos(b(y)) such that

    Σ_y |{b in N(y) : pos(b) > p(y)}| ≤ (k−1)n.                 (1)

Use the reversed key order in that result and send the positions of
F in the whole order by one n-bit mask. In addition, apart from at
most (k−1)r queries, every support of size at least k has price at
least the position of its kth dearest member, where r is rank.
Indeed only queries with an early incidence in the heavy-key scan
can fail this condition, and there are at most (k−1)r such incidences.
The two bounds count different things. The second is useful at low
rank because the number of keys is then small.

## 2. Low rank

Use [path filtering, Sections 1–6](PATH_FILTER.md#1-what-a-low-rank-filter-needs)
with the following changes.

* Find the k dearest support members where present by successive
  extrema from Section 1. Keep every challenger with at least k bad
  partners. The forecast for such a challenger y satisfies
  pos(y) < p(y) ≤ pos(b(y)) except for at most (k−1)r outsiders by
  Section 1. Use an extra mask in the menu to omit exceptions from
  the price targets. After discovering F one need not identify the
  exceptions, since we keep all these challengers anyway.
* For shorter lists use the same shortening and prefix assignments,
  packing paths of **k edges** with k+1 distinct original basis labels.
  In the pruning proof replace B by (k+1)L+1, keep T=kB and H=8CT.
  Before the last extension at most k vertices have been used.
  The split graph, colouring and interval arguments are unchanged.
* Keep the entire projected path when bounding independent families
  of intervals. This is a connected witness on 2k+1 labels. The k
  representatives and two endpoints form a circuit as in the path
  proof. The k+1 basis labels form a cocircuit. Indeed the k
  representatives are independent by the circuit just exhibited,
  so their closure has rank k. Adding any vertex spans every vertex
  by propagation along the fundamental triangles, hence raises rank.
  Thus the representatives themselves form a hyperplane in this
  projection. The path intervals can therefore all be coded together
  with the same independence bound t as before.

Write C_k for the resulting representative constant. Take D at least
max(65536k,32(2+C_k+k)). At rank at most n/D the sample child and
the child on retained labels have combined size at most

    n/8+r + r+5n/32+(k−1)r+C_k r ≤ n/3.

The sample only has to hit cores using actual support maxima. No
order of the path witnesses or of the exceptional keys is required
by that hitting argument.

## 3. Dense calls

Orient the instance to rank at least n/2, reversing the order in
the dual if necessary. Prepare prices on its reversed dual at the
true optimum using (1). Every nonloop outsider is dearer than its
maximum partner there. Exempt the exchanges counted in (1). Give
each insider the least price of its remaining adjacent outsiders,
or n with no such neighbours. Thus on every remaining exchange

    pos(insider) ≤ price(insider) ≤ price(outsider) < pos(outsider).

This assignment also has a short code. At each outsider the exempt
set is a prefix in decreasing key order. Prefix lengths and per-key
counts determine all these sets by unique maximisation of total
position. Their unary cost is O(kn) by (1). Send the basis by a mask.

The [two price probes](../prices/PRICE_CHAIN.md) certify the remaining
inequalities outside a cover of at most ηn vertices. Return to the
working polarity. There exists a reference basis, a cover of at most
ηn labels, and at most (k−1)n exchanges off the cover whose row
member is not certified cheaper than its partner. Find any such
basis and cover by unweighted search.

Put d=8k, A=D+1 and η=1/(16 A^(d+1)). Ignore covered rows and rows
with more than d uncertified off-cover neighbours. At least n/4
rows remain since fewer than n/8 can exceed this degree and η ≤ 1/8.
Suspend covered outsiders. Use [nomination and restoration](STAR_FILTER.md#2-get-many-distinct-nominations-at-low-suspension-cost)
on the remaining rows, allowing d+1 rounds. Each row needs only its
uncertified list and itself. By round d all nominate themselves, since
each earlier outside nomination removed a fresh list member.

With hᵢ suspended outsiders, wᵢ distinct nominees and
z=max(0,maxᵢ(wᵢ−D hᵢ)), we have

    n/4 ≤ w_d ≤ A^d (D ηn + z),     so z ≥ n/(8 A^d).

Use a maximising round. As in the restoration proof, its reversed
dual solve has size w+h and rank h with D h ≤ w. Section 2 applies
by self-duality of the hypothesis. Its w certified winners leave a
general problem of size n−w. Charging low-rank calls at half size
and general calls at full size gives geometric decay as in
[path filtering, Section 7](PATH_FILTER.md#7-complete-recursion).

## What this leaves open

At fixed k a hard family for deterministic linear comparisons must
admit unbounded simultaneous packings of these small connected
witnesses. Even that is easy to arrange in direct sums. The price
argument spends logarithmic bits in t to distinguish components
whose orders might be irrelevant to the real answer. Eliminating
that dependence remains open here.

The proof uses the partial Lean verification of the two linked
filters. [TotalExtrema.lean](../../LinearMatroid/TotalExtrema.lean)
also verifies the dense row count. The packing and composition
arguments above have not been formalised end to end.
