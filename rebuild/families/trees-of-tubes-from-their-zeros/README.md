# Trees of tubes from their zeros

This folder writes 56,674 Lean files of the package `E3CFX`, 28 GB of text, from 39 MB of tables. They are used in input 35, below the module `H2bP2FinalV1`.

## What the files say

The equations of a central configuration are reduced to seven equations in seven complex unknowns, with two real parameters `x2` and `x3`. A **tile** is a small box of the two parameters with a tube around one solution: for each unknown a polynomial of degree 3 in the parameters and a radius, all as whole numbers in units of 2^-80. A **tree** cuts a larger box into tiles.

| files | number | what one file holds |
|---|---|---|
| `E3CFX.*.S000`, `S001`, .. | 34,543 | the numbers of up to 96 tiles, and for each the theorem that the test `checkTileG` answers yes: over the whole box there is exactly one solution in the tube (Krawczyk's test), and a sign condition excludes it, or it is its own mirror image |
| `E3CFX.*.Tree` | 18,036 | the tree over the tiles, the fit of neighbouring tiles, and the theorem `tube_ok`: `ValidTubeIS4` for the box and the set made of all tubes |
| `E3CFX.HYB*.Tree` | 4,092 | links: at a common point of two trees, every solution in the tube of the one lies in the tube of the other; in 31 files between a tree and a tile of another package, in both directions |
| `E3CFX.c2121q01q1k92.Tree.Sig*` | 3 | for one tree a second test on every tile: certain expressions in the unknowns are nowhere zero |

`ValidTubeIS4` are four facts: the set is closed; over each pair of real parameters it holds only finitely many solutions; around each of its solutions over the box it holds a whole neighbourhood, seen from the box; and each of its solutions satisfies `KillPredRealWInScope`, that is, it is one of the solutions that the proof of input 35 may leave out.

The equations stand in coordinates in which they stay finite where one of the unknowns goes to infinity: the library modules `CTK.E1V1`, `CTK.E2V1`, `CTK.E3V1`, `CTK.E3KV1` and `CTK.E5V1`, two of them also turned by a factor i.

## How to call it

```
bash make.sh E3CFX.c10138gS087k197p0112.S000 OUT     # one file, one second; a file of the largest trees some ten seconds
bash make.sh --all OUT                               # all files, 28 GB
bash make.sh --sums                                  # writes nothing, prints the SHA-256 of every text
```

It needs `zstd` and a C++17 compiler for a 64-bit machine, nothing else, and reads nothing outside this folder (`INPUTS.tsv`: none). The option `-ffp-contract=off` in `make.sh` is needed: without it a compiler may join a multiplication and an addition to one step, and the last digits change. All files together take 70 minutes of one processor.

## What the program computes

A tile has 445 numbers. The tables hold only the solution at the centre of its box, and of that only the difference to the solution that the program finds itself, starting from the nearest earlier tile. Everything else follows:

* the boxes, from the box of the tree and its cuts, which always halve;
* the seven polynomials and an approximate inverse of the Jacobian matrix with its two slopes, in double precision (`program/tile.h`);
* the radii and scales, by the same calculation with whole numbers as the test of the kernel (`program/radii.h`);
* the text of the tree with its seams (`program/tree.h`).

The numbers were found with a numerical library in which the order of the single operations for small matrices depends on the processor. Two orders occur, and each tree has one of them throughout. Both are written out step by step in `program/tile.h`, and `data/trees.tsv.zst` says which tree has which; so the kind of processor on which you call the program does not matter. In 72 files, 2,290 numbers hang on digits of the solution below 2^-80, which no text holds; `data/corrections.tsv` has their differences.

The 158 trees that only put smaller trees together, the links and the three `Sig` files, 14 MB of text, stand as they are in `data/small_texts.zst`.

`program/make_tables.cpp` is the way back, from the texts to the tables. The search that cut the boxes until the test held is not in this folder; the proof does not need it. A wrong line in a table cannot make a wrong theorem: Lean would refuse the file.

## Same bytes

All 56,674 texts were written with this program from these tables, and each has the published SHA-256 sum.

Some heads of the short files name the programs and makers that wrote them first; these short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

`lean -DElab.async=false -o S000.olean S000.lean`, with the imported files on `LEAN_PATH`. While Lean compiles such a file it reads only the files that it imports and starts no other program.
