# Trees of boxes beside the end of a curve

This folder writes 72,953 Lean files, all modules whose names begin with `RCN1E`. They are used in input 3, below the theorem `HKN1G.hkn1_final` (module `HKN1G.HKN1FinalV2`).

## What the files say

There is a fixed calculation `P` for each of a few cases: a list of steps with complex numbers that starts from eleven real numbers and 35 constants. A list of conditions `Phi` belongs to it. Each condition is a list of alternatives, and an alternative is a combination of statements such as "the real part of result number 76 is positive". The files prove that **at every point of a box in the eleven real numbers all the conditions hold.** The theorems above use this to exclude one kind of end of a curve of solutions.

A box is cut into halves, again and again, until the conditions can be read off on each small box. So one tree of boxes gives

| file | number | content |
|---|---|---|
| `RCN1E<T>Base` | 9,285 | the constants, the box, and the step from eleven inequalities to "the point lies in the box" |
| `RCN1E<T>K<j>` | 54,174 | up to 40 small boxes (in some cases up to 30), one theorem each; the calculation is done with rigorous enclosures in Lean's kernel (`by decide +kernel`) |
| `RCN1E<T>G<g>` | 209 | only for trees with more than 6,000 small boxes: larger boxes, put together from their halves, for one thousand small boxes |
| `RCN1E<T>Tree` | 9,285 | the remaining larger boxes up to the whole one, and the theorems `tK_root`, `tK_root_den`, `tK_coord` |

## How to call it

```
bash make.sh RCN1EHbGwSmTree OUT     # the files of one tree, about a tenth of a second
bash make.sh --all OUT               # all 72,953 files, 12.7 GB, about two minutes
python3 program/trees.py --list      # only the names
```

It needs Python 3.8 or later without further packages, and the program `zstd`. Nothing is read outside this folder (`INPUTS.tsv`: none).

## Where the data come from

`data/` holds one line for each of the 9,285 trees: the box, the constants, the cuts, and for each small box which alternative holds. The trees were found by a search that halves a box until the enclosures are good enough. The search is not needed here and is not part of this folder: Lean checks every small box again, and a wrong tree would be refused. `program/trees.py` explains each field at its beginning.

## Same bytes

All 72,953 files were written with this program from this data and compared with the published list of SHA-256 sums of the Lean texts: 72,953 are the same. Nothing in the texts depends on the machine, the time or the order.

The heads of the files name the programs and the makers that wrote them first, in short names without any other meaning. They stay because Lean keeps such a head inside the compiled file, and with other words the compiled file would not have the published sum.

The texts come in three forms (`form` in the data). In form 1 a small box has two theorems, the check and its use. In form 2 it has one theorem that tries three checks, the fastest first. Form 3 is form 2 with a few longer proof steps, for boxes that have width zero in one direction; only two trees need it.

## Compiling

`lean --threads=1 -DElab.async=false -o RCN1E<T>K0.olean RCN1E<T>K0.lean`, with the files that it imports on `LEAN_PATH`: first `Base`, then the `K` files, the `G` files where there are any, and `Tree`. While Lean compiles such a file it reads only the files that it imports and starts no other program. A file needs 7 to 10 GB of memory, most of it for Mathlib. In 33 compiles that we timed a `K` file took from half a minute to twelve minutes on one processor; a `Base` file or a small `Tree` file takes 10 to 20 seconds, the `Tree` file of a large tree longer.

## The compiled files

A file in which Lean gives no warning compiles to the published SHA-256. That is so for the `Base`, `G` and `Tree` files and for the 6,535 `K` files of form 1. In the 47,639 `K` files of forms 2 and 3 Lean warns that the later checks behind `first` are never reached, and it stores this warning in the compiled file together with the full path of the text. Such a file therefore has another SHA-256 for every reader, while all its constants are the same. We compiled nine files out of this folder: the seven without a warning had the published sum, and of the two `K` files of form 2 each had it once the text lay under the path where it was first compiled.
