# Chain cover boxes: which small box holds the point

This folder writes 18,963 Lean files, all modules `TY3CSB2.<record>V1` (input 3). Every file belongs to one record of the
search in a chart of a chain of three bodies and proves one theorem, `TY3C.SB2.<record>.cover`.

## What a file says

The record holds a root box in four real numbers and a tree of nodes. At every node a stage of a fixed calculation with
certified enclosures narrows the point down, or the box is cut into two halves. `cover` says: if the numbers of the chart
satisfy the premises of the record, lie in the root box and in the first bounds, and the stage certificates hold (they
are hypotheses here; the theorems of the module `TY3FP`, `TY3FM` or `TY3FM4` supply them), then the point lies in one of
the small boxes `cs_k<i>`, `hs_k<i>`. On each of these boxes a leaf of the record excludes a solution; that is proved
elsewhere, and `TY4GA.G.*` puts both together.

The proof is written step by step by the program: every inequality between numbers is one check in Lean's kernel
(`by decide +kernel`). The program first does every check itself with exact fractions (the same rule as the Lean function),
and stops when one fails, so that no file is written that Lean would refuse.

## How to call it

```
bash make.sh TY3CSB2.p_r13d32_tm1d8_O_gP1_sP1_eP1V1 OUT    # one file, about half a second
bash make.sh ALL OUT                                        # all 18,963 files, 4.1 GB, about ten minutes
```

It needs Python 3.8 or later without further packages, and the program `zstd`. Nothing is read outside this folder.

## The data

`data/records/` holds the 18,963 records (the nodes, their boxes, the numbers of every stage and the small boxes), 400 to a
file, one record a line, only the numbers that the program reads. `data/index.tsv` names for every record its block and
line, whether the stages use the program copy `TY3FM4`, and the names of constants that are not the usual ones.
`data/inputs.json` is the order of the inputs of the fixed calculations. The records come from a search that cuts the box
until every small box can be excluded; the search is not needed here and is not part of this folder, Lean checks its result.

## What repeats

Neutral head: the head comment (four lines, stored in the compiled file) is written here in neutral words, with the same
number of lines as in the files that were compiled. Nothing else differs: with the old head all 18,963 texts were the
compiled ones to the byte. `texts.sha256.tsv` holds the SHA-256 of every text as this folder writes it.
The files were compiled with `lean --threads=1 -DElab.async=false`, about seven seconds a file. While Lean compiles such a
file it reads no data file and starts no program.

`data/new_sums.tsv` has three fields: module, SHA-256 of the text as it was compiled, SHA-256 of the text as this folder writes it (with
the neutral head).
