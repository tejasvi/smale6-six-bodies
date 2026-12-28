# Boxes whose faces hold no zero, by trees of halved boxes

`program/one_box.py` writes the 122,246 Lean files of the package HE5W (input 35) from one table, `data/boxes.jsonl`, one line a box. There are 1,018 boxes `NAME`. A box has three kinds of files:

- `HE5W.NAME_D`: the whole numbers of the box, at the scale 2^48;
- `HE5W.NAME_M000`, `_M001`, ..: the leaves of its tree, at most 80 a file. The kernel computes a fixed test (`chkFT2`; in the 87 boxes of the first writer `chkFT`) on the numbers of the file and it answers yes;
- `HE5W.NAME`: the parts put together. Its theorem `noFaceC` says `E5NoFaceC` for one box B in the seven unknowns and one cell of (x2, x3): a zero of the seven equations that lies in B over this cell lies strictly inside of B, so none lies on a face of the box.

`bash make.sh MODULE OUT` writes the whole box to which MODULE belongs (all its files come out of one search). `bash make_many.sh NAMES OUT` takes a file with many names and writes several boxes at a time.

## How a box is made

The table gives the cell in x2 and x3 (fractions with a power of 2 below) and thirteen whole numbers at the scale 2^36: the rectangle of the box in x2 and x3 - x2, and centre and half side of the squares in which the unknowns lie. The numbers come from earlier steps of the proof; the theorem in `NAME` states all of them, so nothing about their origin has to be believed. The program halves the box again and again. Floating-point numbers only help it to choose (which side is halved next, which root, which multiples of two equations are added); every test is computed in whole numbers, exactly as Lean's kernel computes it later, and before a file is written every leaf is tested once more. A wrong choice makes a tree longer, never wrong.

Five writers made the boxes; the field `writer` says which one. `splits` says into how many parts the cell was cut before the search began.

| writer | boxes | difference |
|---|---|---|
| `e5fb_emitw_v2` | 87 | first form of the test (`chkFT`) |
| `e5fb_emitw2_v1` | 746 | second form (`chkFT2`), good for large x3 - x2 |
| `e5fb_emitw2p_v1` | 143 | the same, after cutting the cell into parts that are searched side by side |
| `e5fb_emitw2pr_v1` | 1 | the same, with a bound for one radius of its own |
| `e5fb_emitw2x_v1` | 41 | the same, with the fields of the box written out as fractions |

## It repeats to the byte

The files come out with the SHA-256 of the list of the Lean sources, on another machine and with another version of Python than the first time: all 122,246 files of the 1,018 boxes were written again and compared, none was different. One thing had to be written out for that, `program/complex_root.py`: `cmath.sqrt` and `abs` of a complex number use a function of the C library (`hypot`) that has two forms, with and without fused operations, and one value in eight then has another last digit. All our boxes were searched with the form that has fused operations; `program/from_glibc.py` has it in plain steps for every machine (`ROOT_FORM=plain` gives the other form); that file stands under the licence of the C library, LGPL-2.1-or-later. The division of complex numbers stands there in plain steps too, since on some processors the compiler of Python fuses them.

## Head comments

The files have no comment that names a maker, with one exception: in the 41 boxes `W1X_*` one stored comment `/-- .. -/` has the short name of the program from which the box was taken. It stays as it is.

## Versions, time, options

Python 3.13.5 and 3.14.4, standard library only (3.13 or newer has `math.fma`; with an older one the program computes it exactly, more slowly). A box is written as a whole, one to two seconds a file on one processor: some seconds for the smallest (four files), one to two hours for the largest (4,846 files), where up to eight processes share the work. All files together take some 50 processor hours. Lean 4.35.0 with `--threads=1 -DElab.async=false`. The program reads nothing outside of this folder (`INPUTS.tsv`: none). Lean reads nothing but the imported files while it compiles these; the tests themselves (`HpExt3.E5FaceDefsV1`, `V2` and the theorems about them) stand in the library.
