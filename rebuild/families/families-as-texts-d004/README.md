# Small families as texts

47,995 Lean files in 1 family, all names in `texts.list`; in the first column of the table a `#` stands for any number. They were printed by programs out of tables of numbers that a search had found; as texts they are small, so they go out as they are.

| family | files | compiled file, packed (KB) | what a file says |
|---|---|---|---|
| `SlotA#` | 47,995 | 19 | one slot of a cell: the kernel tests its boxes with their labels (tbLeafsOK) and, for each root, the trees over a grid of squares (trootOK), and all answers are yes |

## Size

The texts were not measured. The compiled files hold the same numbers and pack to 0.9 GB together; the texts are expected to stay below that.

## Compiling

Lean 4.35.0. The options were not collected: the usual one stands in `MAP.tsv` with a question mark. Which files the finished proof uses, and by way of which others, stands in the fourth column of `MAP.tsv`.

## Stored heads

Where a text begins with a comment `/-! .. -/`, the compiled file holds the same comment; it names at most the program that printed the text.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 47,995 files 8,163 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
