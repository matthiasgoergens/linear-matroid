# Gabow’s conjecture for prescribed binary basis pairs

**Computational result, 23 December 2026.** Every pair of disjoint bases
of a binary matroid of rank at most seven can swap places in exactly
one symmetric exchange per element of the first basis. The tests also
succeed for every complementary pair of the specific rank-nine matroid
in [Larson, Example 1.4](https://arxiv.org/pdf/2607.02208#page=3).
These are finite computational results. We have not established novelty.
For history and the general conjecture see [the literature notes](../OPEN_PROBLEMS.md#gabow).

## Exhaustive calculation

From the repository root, compile and run using a C++17 compiler with
the GCC/Clang bit-count builtins.

```sh
c++ -std=c++17 -O3 -Wall -Wextra gabow/exhaust.cpp -o /tmp/linear-gabow
for r in 1 2 3 4 5 6 7; do /tmp/linear-gabow "$r" || break; done
```

| Rank | Matrices explicitly checked | Labelled invertible matrices covered |
| ---: | ---: | ---: |
| 1 | 1 | 1 |
| 2 | 2 | 6 |
| 3 | 9 | 168 |
| 4 | 111 | 20,160 |
| 5 | 4,133 | 9,999,360 |
| 6 | 464,427 | 20,158,709,760 |
| 7 | 160,001,164 | 163,849,992,929,280 |

Rank zero is vacuous. Discard everything outside the two bases. Contract
any common elements if the starting pair overlaps, since they can remain
fixed in both bases. Use the first basis as coordinates, yielding [I | A]
for some invertible binary r by r matrix A. Row and column permutations
of A simply relabel the two parts. For sets S of identity labels removed
and T of second-basis labels inserted, both resulting sets are bases iff
A[S,T] and A[Sᶜ,Tᶜ] are nonsingular. Eliminate the unchanged identity
columns on each side to see this. Thus we need nested pairs of row and
column sets growing from empty to full, one index per side per step.

### Why the enumeration covers every matrix

1. Sort the rows by nondecreasing Hamming weight, retaining all orders
   within a weight. Sort columns lexicographically with ones before zeros.
   Column permutations preserve row weights. During row generation,
   adjacent columns still tied on the earlier rows must have no 0-to-1
   transition between them. This is exactly the mask test with `tied`
   in [exhaust.cpp](exhaust.cpp). Every full sorted matrix has a unique
   chain of prefixes.
2. Discard dependent row prefixes. At depth d the first d dual vectors
   pair as the identity with the rows so far. The rest are a basis of
   their common null space. A row is admissible precisely when it pairs
   nontrivially with one of the latter. Swap that dual vector into position
   d and add it to the other dual vectors pairing to one. This preserves
   the invariant and gives the rows of the inverse transpose
   of A at termination.
3. For every checked matrix, count r! distinct original column orders,
   since invertibility implies all columns are distinct. For row weight
   multiplicities m_j there are r! / ∏ m_j! ways to interleave the
   weight classes, preserving the relative order in each. Stable row
   sorting followed by column sorting recovers this unique representative.
   These multiplicities sum to ∏_{i=0}^{r−1} (2^r − 2^i), independently
   checked at every rank. Representatives need not be distinct up to
   unrestricted row and column permutations.

### How witnesses are found and checked

The search simultaneously performs elimination on A and its inverse
transpose. By the complementary minor identity, a nonsingular prefix
of the latter witnesses the corresponding nonsingular suffix of A.
Try any common nonzero pivot in the unused rows and columns and backtrack
if necessary. For the positive result the search heuristic need not be
trusted. Each returned pair of permutations is checked by fresh binary
elimination on both required submatrices of **the original A** at every
step, including the full matrix. A failed search prints its input and
stops. A rank-7 exhaustive run used 25,606,079 backtracks.

### A greedy trap already in rank three

Gabow already illustrated this obstruction in [his 1974 technical
report, Figure 2 and §4](https://spl.cde.state.co.us/artemis/ucbserials/ucb51110internet/1974/ucb51110053internet.pdf#page=9).
In his labels the first swap (3,6) leaves an indecomposable two-item
exchange, whereas (1,6), (2,4), (3,5) succeeds. His question asks for
the existence of a successful ordering. The example below is a
rediscovery of the obstruction to arbitrary first choices.

Take first basis e₁,e₂,e₃ and second basis
x = e₁+e₂, y = e₁+e₃, z = e₁+e₂+e₃ over GF(2).
Swapping e₁ for z is legal. It leaves {z,e₂,e₃} opposite {e₁,x,y}.
None of the four unused pairs is legal. For example swapping e₂ for x
leaves {z,x,e₃} dependent, and swapping e₂ for y makes the other
basis {e₁,x,e₂} dependent. Interchanging coordinates 2 and 3 gives
the other two failures. Yet the three swaps (e₁,x), (e₂,y), (e₃,z)
succeed. This refutes the rule that every valid prefix extends.

## Individual instances and negative certificates

```sh
python3 gabow/check.py
python3 gabow/check.py gabow/larson.txt --basis 1 2 3 7 8 9 13 14 15
python3 -B gabow/test_check.py
```

Use Python 3.10+ and an r by 2r binary matrix, one row per line.
[larson.txt](larson.txt) transcribes Example 1.4. [check.py](check.py)
enumerates one orientation per complementary pair by requiring label 1
in the first basis. The reverse follows by complementing each state.
The input basis test and the witness test are cross-checked by elimination
and by enumerating the binary span, respectively. The latter is exponential
and intended for small instances. Of 2,784 unordered complementary
pairs, 864 split three adjacent label pairs, 1,728 split seven and 192
split nine. All pass. Larson separates different unordered decompositions.
Our path stays within the component of its starting decomposition.

With a prescribed basis, output is JSON. Bit i−1 encodes label i in the
current first basis. A path lists successive masks. If reversal is
impossible, the negative certificate is a set of reachable masks containing
the start, missing its complement and closed under every legal forward
exchange. A forward exchange removes an unmoved original item and inserts
an unmoved opposite item. The independent verifier checks these conditions
without running the search. A negative result exits with status 1.
The negative branch is tested on an artificial state graph.

## Trust boundary

[Gabow.lean](../LinearMatroid/Gabow.lean) proves correctness and completeness
of the abstract closed-set certificate on a finite graph, and correctness
of a depth-bounded Boolean reachability test for a graph graded by unit
steps. The number already exchanged is such a grading. The Lean file
does not verify the C++ enumeration, the Python implementation, the
matrix identities or the numerical results above. Those rely on the
written reduction and executable checks. The C++ arrays and count types
are configured for rank ≤ 7. Rank 8 is outside this run.
