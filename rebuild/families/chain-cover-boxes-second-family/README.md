# Chain cover boxes, second family: which small box holds the point

This folder writes 18,632 Lean files, all modules `TY3CH3.<record>V1` (input 3). Every file belongs to one record of the
search in a chart of a chain of three bodies and proves one theorem, `TY3C.H3.<record>.cover`. The folder
`chain-cover-boxes` does the same for the sister family `TY3CSB2`; the program is the same one, only the names of the
family differ.

## What a file says

The record holds a root box in four real numbers and a tree of nodes. At every node a stage of a fixed calculation with
certified enclosures narrows the point down, or the box is cut into two halves. `cover` says: if the numbers of the chart
satisfy the premises of the record, lie in the root box and in the first bounds, and the stage certificates hold (they
are hypotheses here, supplied elsewhere), then the point lies in one of the small boxes `cs_k<i>`, `hs_k<i>`. On each of
these boxes a leaf of the record excludes a solution; that is proved elsewhere, and the modules `TY3GA.G.*` put both together.

The proof is written step by step by the program: every inequality between numbers is one check in Lean's kernel
(`by decide +kernel`). The program first does every check itself with exact fractions (the same rule as the Lean function),
and stops when one fails, so that no file is written that Lean would refuse.

## How to call it

```
bash make.sh TY3CH3.h3i_sm_em_r10_1_t1_8_gmV1 OUT    # one file
bash make.sh ALL OUT                                  # all 18,632 files
```

It needs Python 3.8 or later without further packages, and the program `zstd`. Nothing is read outside this folder.

## The data

`data/records/` holds the 18,632 records (the nodes, their boxes, the numbers of every stage and the small boxes), 400 to a
file, one record a line, only the numbers that the program reads. `data/index.tsv` names for every record its block and
line and the names of constants that are not the usual ones (its fourth column is 0 throughout in this family).
`data/inputs.json` is the order of the inputs of the fixed calculations. The records come from a search that cuts the box
until every small box can be excluded; the search is not needed here and is not part of this folder, Lean checks its result.

## What repeats

Neutral head: the head comment (four lines, stored in the compiled file) is written here in neutral words, with the same
number of lines as in the files that were compiled. Nothing else differs: with the old head all 18,632 texts were the
compiled ones to the byte. `texts.sha256.tsv` holds the SHA-256 of every text as this folder writes it.
