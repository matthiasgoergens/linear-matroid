# Python prototypes and checks

Start with the [research notes by topic](../notes/README.md). Each note links
to its experiments where available. The scripts share helper modules, so run
them by path from the repository root.

| Topic | Implementation | Check |
| --- | --- | --- |
| [Two-sided quotas](../notes/heaps/TWO_SIDED.md) | [two_sided.py](two_sided.py) | [Stress tests](check_two_sided.py) |
| [Applications in the paper](../paper/README.md) | [two_sided.py](two_sided.py) | [Small exhaustive optima](check_applications.py) |
| [Destructive meld](../notes/heaps/MELD_SYNC.md) | [meld_sync.py](meld_sync.py) | [Heap tests](test_meld_sync.py) |
| [Executable Lean solver](../notes/heaps/DIRECT.md) | [TwoExecute.lean](../LinearMatroid/TwoExecute.lean) | [Compare with Python](check_direct.py) |

For example, run

```sh
python3 -B scripts/check_applications.py
python3 -B scripts/test_meld_sync.py
```

Older commands that refer to a Python file in the repository root now need
the prefix `scripts/`. The [shy heap implementations](../shy/),
[other experiments](../experiments/) and [Gabow examples](../gabow/) keep
their own directories.
