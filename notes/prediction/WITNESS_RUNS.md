# Changing the reference basis after every decision

[Sharing a cover across a tree](SWITCH_COVER.md) charges repeated
violations once per constant-sign run. A single ordinary cover
suffices for an arbitrary sequence of feasible unordered swaps
retired immediately after each batch.

We can abandon the fixed basis that caused the [sorting obstruction](PIVOT_COST.md).
The price of this freedom is that a label hiding failed comparisons
can sometimes cause more than one mistake. There is a precise bound
in terms of the sequence of uses of that label, sharp even on binary
matroids.

Work in increasing, tie-broken weight order. At any point in the
current minor choose either move, using any new reference basis.

* Predict a winner x, give a cocircuit containing x and contract x.
  The test asks that x be cheapest in the cocircuit.
* Predict a loser x, give a circuit containing x and delete x.
  The test asks that x be dearest in the circuit.

The witness can be fundamental at a completely different basis on
each move. No exchange pairing is needed. Stop whenever desired.
The tests are for analysis and can fail. Only the moves are executed.
If desired, all tests can be checked afterwards using two batches
of [set extrema](../../THEORY.md#verification-and-sampling).

## Counting runs

Draw an edge from each predicted label to every competitor violating
its test. Let H be **any** vertex cover of the resulting graph.
For each h in H read the moves chronologically, writing a short word.

* At a prediction outside H whose witness contains h, write D for
  a winner prediction and C for a loser prediction.
* At h's own removal write C for contraction or D for deletion.
* Skip everything else, including other covered predictions.

Count maximal runs of D in the word, equivalently transitions C to D
after prepending C. Let b be the sum of these counts over H and W
the set of predicted winners. For the true optimum G,

    |W − G| ≤ |W ∩ H| + b.

In particular any number of different bases is allowed with at most
2|H| errors if each word has at most one D run. The order C…D…C
is fine. The dual version bounds wrong loser predictions.

For an application, on two supplied bases of size q it suffices to
produce such moves in expected O(q) comparisons with

    E[ |W| − 96 (|W ∩ H| + b) ] ≥ δq

for an absolute δ > 0 on every input, by [noisy prediction](../certificates/NOISY.md).
The algorithm need never find H. We do not know a general construction
achieving this score. The theorem gives a way to analyse changing
references without paying once per change of basis.

## Proof and a smaller rank charge

In a parallel calculation used only in the proof, take every label
of H out of play at the outset. Initially contract all of H. Maintain
a status for each such label, contracted or deleted, dictated by its
most recent letter. Update before processing each move. After a
covered label's own move its status is permanent. Outside H carry
out the original moves.

All initial winners in this auxiliary problem win in the original
problem. Contracting H conditions each rank test on at least all
cheaper labels. Now consider a prediction x outside H.

* For a winner, all covered members of its cocircuit are deleted.
  The other competitors are dearer. The complement of the cocircuit
  is a hyperplane avoiding x in the actual minor. It contains both
  the temporarily contracted labels and every cheaper free label.
  Thus x wins in the auxiliary problem.
* For a loser, all covered members of its circuit are contracted.
  The rest of the circuit apart from x is cheaper. Together these
  labels span x, so it loses in the auxiliary problem.

This argument uses the original witness only as a rank certificate.
There is no need for it to remain a minimal circuit or cocircuit.
Correct moves preserve all remaining optimum decisions. A covered
move itself does nothing after its status update.

Moving a label from deleted to contracted can only remove winners
among the free labels, by diminishing returns. In the opposite
direction winners can only appear. With free set A and total
contraction set changing from C to D ⊆ C, their exact increase is

    [r(D ∪ A) − r(D)] − [r(C ∪ A) − r(C)].

This is at most r(C) − r(D) ≤ |C − D|. It is zero, for example,
if D already spans C. One may charge the displayed increase for
each release instead of counting letters, including simultaneous
releases. When changing both ways, add contractions first and then
release, or use any intermediate path reaching the required status.

Every predicted winner outside H that was originally a loser must
have appeared as a new winner at least once. The covered predictions
cost at most |W ∩ H| more. This proves the bound.

## Why a static cover alone fails

In a binary vector space with independent h,e₁,…,eₘ take labels

    h,    wᵢ = eᵢ,    dᵢ = eᵢ + h.

Put all d's before h, followed by the w's in index order. Greedy
selects all d's and h. For i from 1 to m do the following.

1. Contract wᵢ predicting it wins. Use the cocircuit consisting of h
   and all remaining w's. Its complement, the remaining d's, spans
   a hyperplane missing every member of the cocircuit.
2. Delete dᵢ predicting it loses. Its circuit is now {dᵢ,h} since
   contracting wᵢ made them parallel.

Every failed comparison touches h. Yet all m winner predictions are
wrong. The word at h is (DC) repeated m times, charging exactly m.
This also shows why we must track appearances in both kinds of
witness when changing bases freely.

## Checks

[WitnessRuns.lean](../../LinearMatroid/WitnessRuns.lean) proves the rank
tests, the release bound and accumulation for arbitrary finite traces
of changes and locally correct moves. Converting a covered sequence
to such a trace and the binary example are written arguments.
[scripts/check_witness_runs.py](../../scripts/check_witness_runs.py) checks all covers of
3,000 random binary traces, verifies the witnesses by rank, and
tests the sharp family through m = 32.
