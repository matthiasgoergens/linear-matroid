# Research notes

[Project home](../README.md) · [Alphabetical index](INDEX.md) · [Research log](LOG.md)

For an introduction, read [the model and basic bounds](../THEORY.md).
The [research status](../STATUS.md) tracks results and outstanding questions.
[The Lean guide](../FORMAL.md) explains the scope of the formal proofs.

## Algorithms for arbitrary matroids

* **[General upper bounds](general/)** · [Pay for hidden splits by counting public continuations](general/FUTURE_TREES.md)
* **[Sampling, filtering and random minors](sampling/)** · [Karger filtering has an exact order-independent distribution](sampling/FILTER_LAW.md)
* **[Learning and testing candidate bases](prediction/)** · [How much do we need to learn per comparison?](prediction/POSTERIOR.md)
* **[Turning predictions into exact answers](repair/)** · [Constant-error prediction suffices for exact matroid optimisation](repair/PREDICT.md)
* **[Choosing which elements to compare](rivals/)** · [Which two labels compete?](rivals/RIVALS.md)
* **[Pivots, prefixes and order forecasts](pivots/)** · [How far does a lazy pivot buffer need to descend?](pivots/LAZY_PIVOTS.md)

## Structural methods

* **[Matroid classes, minors and composition](structure/)** · [Reducing optimisation to highly connected minors](structure/MINORS.md)
* **[Basis exchanges and matchings](exchanges/)** · [Which pairs can still change the optimum?](exchanges/SWAP_COMPONENTS.md)
* **[Certificates, nominations and covers](certificates/)** · [Local repair after near-sorting](certificates/LOCAL_REPAIR.md)
* **[Connectivity and cut estimates](cuts/)** · [Pay for winners across a cut](cuts/CUT_LOAD.md)
* **[Boundary summaries and continuation queries](boundaries/)** · [Live elements across a matroid cut](boundaries/BOUNDARY.md)
* **[Layouts, release histories and scans](layouts/)** · [All prefix bases at bounded layout deficit](layouts/DEPTH_SCAN.md)
* **[Row projections and parallel classes](projections/)** · [Exactly when the two-outsider test misses](projections/CLASS_VARIATION.md)
* **[Order ideals and rank relaxations](ideals/)** · [Small rank errors on possible prefixes suffice](ideals/IDEAL_GAP.md)

## Applications and shared computations

* **[Heaps, scheduling and hierarchical quotas](heaps/)** · [Shy heaps, observable soft heaps and matroid certificates](heaps/HEAPS.md)
* **[Spanning trees and graphic reductions](graphic/)** · [Forget the search history when building an MST](graphic/MST_ROOT.md)
* **[Batched optimisation and set extrema](batches/)** · [Correct many predicted bases on the same keys](batches/BATCH_CORRECTION.md)
* **[Shuffled packets and repeated keys](packets/)** · [Optimise across arbitrary sibling shuffles without learning them](packets/SHUFFLE_COUNTS.md)
* **[Trees, circuit covers and comparison requests](trees/)** · [One tree can test many hidden spanning sets](trees/TREE_SPANS.md)

## Information and limits

* **[Order entropy and dependent inputs](entropy/)** · [How much randomness does matroid greedy need?](entropy/ORDER_ENTROPY.md)
* **[Noisy observations and posterior bounds](channels/)** · [Looking at a prefix through Gaussian noise](channels/CHANNEL_SPLIT.md)
* **[Hidden prices, codes and forecasts](prices/)** · [Learning a short list of possible dual prices](prices/PRICE_CHAIN.md)
* **[Adaptive tests and sparse representations](adaptive-tests/)** · [Hiding exchanges from whole set-minimum queries](adaptive-tests/EXTREMA_PACKING.md)
* **[Interleaving and projection experiments](interleavings/)** · [How much can a random order of whole blocks reveal?](interleavings/BLOCK_ORDER.md)
* **[Lower bounds and limits of restricted algorithms](lower-bounds/)** · [A superlinear lower bound for algorithms combining local optima](lower-bounds/LOCAL.md)

## Maintaining the notes


Run commands in the notes from the repository root unless indicated otherwise.
To add a note, give it a unique filename and a first-line Markdown title.
Run `python3 tools/note_index.py` to update the topic pages and alphabetical index.
For a new topic, first create its README with a title and add the topic to this page.
