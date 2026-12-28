# A lazy comparison tree for adaptive matroid requests

[Adaptive product requests](../batches/ADAPTIVE_PRODUCT.md) allow
independent nonidentical keys shared across many successive scans.

Fix k keys in hidden strict order σ. A client keeps asking for the
minimum basis of a matroid of its choice on these keys, seeing each
answer before deciding what to ask next. Even the number of requests
may depend on the answers. The client sees no private comparisons.
More generally allow the greedy increments of any normalised
submodular function. Unused keys have zero marginal.

**Theorem.** Let T describe the finite conversation, including enough
to reconstruct all queries and answers. For any prior, the expected
comparison count over the **whole** conversation is

    O(k + H(T) + log₂(k!) − H(σ)).                              (1)

For a fixed deterministic client the answers alone determine T.
In particular under uniform σ the cost is optimal up to the additive
linear term by binary coding. The solver is online, needs no prior,
and is correct on every order. Its coins can be fixed for a given
prior and client. A client with external information correlated with
σ is fine if T still specifies the requests. Only weight comparisons
are counted. All logs are binary.

For example, start with a uniform permutation and ask any sequence
of set minima where the next set is chosen from earlier answers.
If there are at most 2^k possible answer histories then the whole
interaction costs O(k) expected comparisons. An answer history
need not be a short list of labels. The client could ask redundant
questions for arbitrarily long stretches. To ask a set minimum use
a rank-one matroid with all labels outside the set made loops.

The starting point is [one submodular scan](../packets/PACKET_GREEDY.md).
Simply repeating it could pay k per request. Instead, give every key
a permanent path through the same shallow tree, advancing it only
when a request forces another step. A previous decision can be
forgotten without losing any comparisons paid for so far.

## One order, many witnesses

Fix the requests and answers realised on σ. For a request f with
answer x, call S tight when f(S) = x(S). Tight sets include all
prefixes and are closed under union and intersection by submodularity.
Draw a directed edge i → j for distinct keys when every tight set
containing j contains i. Necessarily i precedes j. Take the union
of these graphs over all requests. Let dᵢ be the nearest incident
distance in true ranks, using k when isolated. We will spend

    O(k + Σᵢ log₂(k/dᵢ))                                        (2)

in expectation **for each fixed conversation**.

The graph is known from T for coding purposes. Exactly the
[offset code](../packets/PACKET_GREEDY.md#2-paying-for-the-active-items)
bounds the mean of (2) by (1). To recall why, mark which side gives
the nearest neighbour of every nonisolated vertex and use only
the side giving greater total savings. Every pointer on that side
chooses the latest predecessor or every pointer chooses the earliest
successor. Incoming multiplicities in unary specify all pointers
in O(k) bits. Changing any of those choices would change the sum of
destination ranks strictly in the same direction. The pointers are
acyclic. Send absolute ranks for nonpointers and offsets for pointers.
In L = floor(log₂ k)+1 bits per rank, an offset d can save
floor((L−bits(d))/2) bits less one by using that many ones, a zero,
then the value in the remaining L minus twice that many bits.
Together with a prefix description of T this encodes σ. Since
kL = log₂(k!) + O(k), the stated expectation follows.

## Permanent pivots

For k ≥ 2 put h = floor((log₂ k)/8), B = 2^h. Sample B⁴ keys
independently with replacement and sort them for O(k) comparisons.
Use the sample order statistics at indices j B³ for 0 < j < B
as splitters in a balanced binary search of depth h. To handle
repetitions put a splitter itself on the left. Empty cells are fine.
All splitters are real keys. Give each key a cached path, initially
empty. A request can read previously learned bits for free.

For a request start with its submodular function on all keys.
At each cell remove all constant marginals, outputting their values.
This needs only structural tests, comparing the marginal at the
empty and full possible predecessor sets. If active keys remain,
advance each through this cell's split. Recurse on the left by
restriction and on the right after contracting the left. A splitter
can be outside the active set. At depth h instead insert every
remaining active key into a persistent sorted list for that cell
if absent, using binary search. The restricted order is now known.
Nothing removed from one request is lost to future requests.

At every active visit of i there is another active key joined to i
by an edge of **this request** in the cell. Indeed without an
incident dependency both its singleton and its complement would be
tight, by intersection and union respectively, forcing a constant
marginal. Removing such modular terms preserves other dependencies.
For a subproblem between tight prefixes A and D, any tight separator
S of two remaining keys clips to A ∪ (S ∩ D), still tight and still
separating. Thus local dependencies lift. This is the same argument
as for a median split and does not require a balanced active set.

## The cost of reactivations

With probability 1−O(1/B), every depth-j cell spans at most 4k/2^j
positions at once. Here are details avoiding any independence
assumption about the requested functions. For each interior sample
quantile l/B, test the counts up to ranks floor((l−1)k/B) and
ceil((l+1)k/B). Their means lie at least B³ below and above the
target l B³ respectively, and variances are at most B⁴. Chebyshev
and a union bound give failure probability at most 2/B. On success
each boundary differs from its ideal rank by at most k/B+1.
At depth j the span is at most k/2^j + 2k/B + 2 ≤ 4k/2^j
for B ≥ 2, since k ≥ B⁸. At B = 1
the root alone suffices.

On success let j be the deepest active visit of i over **all**
requests. The witness gives 2^j dᵢ ≤ 4k. There are at most j+1
paid path comparisons, regardless of gaps between visits. A terminal
insertion happens only when j = h and costs at most 8(h+1) extra
comparisons, once. Thus (2) holds. Failure costs O(k log₂ k) even
over an arbitrarily long conversation, contributing O(k) in
expectation. This proves the theorem. For fixed requests with
side information the private tape must be independent of them
conditional on the order. The pointwise span event itself is
simultaneous over all requests.

## Application to repeated permutations in a hierarchy

A public tree groups n labels. Each node concatenates its children
in an order obtained by restricting one common hidden permutation
σ of k ≤ n names to its own public list of distinct names, possibly
reversing it. Allow fixed-order nodes as well. Assume we can compare
any two names by one weight comparison, for instance because one
node uses all names. Different occurrences of one name can have
entirely different matroid roles.

**Every matroid** on the leaves takes expected O(n + log₂(k!) − H(σ))
comparisons. Walk down the tree requesting child counts by the
submodular rank of the indicated unions. For reversal use
g(S) = f(E−S) − f(E), a normalised submodular function whose forward
increments are negatives of f's reverse increments. For omitted
names ignore them in evaluating sets. Counts determine the child
minors [without sorting](../packets/PACKET_GREEDY.md#3-recover-a-child-minor-from-counts-alone).
The complete conversation is determined by the final basis since
each count is the number of its leaves in a subtree. Thus H(T) ≤ n.
If the promise fails, simulated name comparisons could be
inconsistent. Keep the possible supported orders consistent with
the actual comparisons, switching to full sorting when none remain.
Verify the returned basis in [expected linear comparisons](../../THEORY.md#verification-and-sampling)
and sort on failure to ensure correctness off support.

In the two-level case even the packet order may be arbitrarily
correlated with σ and chosen adversarially. Pay separately for
discovering packet counts, for example by
[unequal multiplicities](../packets/SHUFFLE_COUNTS.md#a-comparison-bound-for-unequal-multiplicities).
Given those counts run the client on the internal orders only.
The same n-bit encoding supplies both the realised external counts
and every answer. In particular for m packets of size k each using
all names and k ≥ (1+log* m)², the total cost is linear for
uniform σ even with an arbitrary outer order. Indeed the extra cost is at most
O(m H log₂²(2H+k)) for H = 1+log* m, which is linear for k ≥ H².
For smaller k one still needs an outer-order hypothesis or a faster
count solver.

## Verification

[AdaptiveShuffle.lean](../../LinearMatroid/AdaptiveShuffle.lean)
checks the incident witness from tight closure given dependency
lifting, and the arithmetic for a key's deepest visit.
[PacketGreedy.lean](../../LinearMatroid/PacketGreedy.lean) checks
clipping and modular removal. The online algorithm, sampling,
coding and applications are written proofs.
