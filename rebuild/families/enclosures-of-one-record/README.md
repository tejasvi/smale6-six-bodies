# Enclosures of the steps of a program on one record: the files in other forms

4,418 Lean files of the packages `F2RS1` (3,615), `CCZ3` (515), `CCWA` (266) and `F2WA` (22). They are used in input 3. The other 104,520 files of `CCWA` and `F2WA` are written by the program in the folder `enclosures-of-steps-on-one-record`; the files here have other forms, which that program does not write. They go out as texts: `texts.list` holds the names, one a line, sorted. The sums of 3,860 of them stand in the published list. In the other 558, the files `CCWA.ccS001s.M<number>p<number>` and `CCZ3.<batch>.M<number>p<number>`, one comment line is shorter than in the text of the list: a remark on where the file came from was taken out. Nothing else was changed, and a plain comment does not enter the compiled file. `data/new_sums.tsv` has the name, the sum in the list and the sum of the text as it stands here.

## What the files say

A record (`recP`) is a small box in two real parameters and, over this box, polynomials of degree 2 for six complex coordinates, each with a radius for its real and its imaginary part. All these numbers are integers over 2^80. The record is cut into leaves: a part of the box (`cell<i>`) together with a small range of a further parameter `t`.

A fixed program is a list of steps with complex numbers, which starts from these coordinates and from `t`. For each leaf a file holds a table (`hl<i>`): for certain steps of the program an enclosure of the result.

| theorem | content |
|---|---|
| `cok<i>` | a fixed test on the table answers yes, computed in Lean's kernel (`by decide +kernel`) |
| `s1_<i>` | at every point of the leaf the results of these steps lie in the enclosures |

The files that import them use `s1_<i>` to exclude the record. Nothing here has to be believed: with an enclosure that is too small the kernel would refuse the test.

## The forms

| files | program | statement of `s1_<i>` | an enclosure |
|---|---|---|---|
| `F2RS1` | `JK2KG.HC1.rootProg` | `Stage1SoundT4` | a centre and a radius for the real and for the imaginary part, integers over 2^80; packed into one long number |
| `CCWA`, `F2WA` | `EBLab.TPMonoI.rootProg` | `Stage1SoundT4R` | a centre and two half sides, integers over 2^256 |
| `CCZ3` | `M5EBP.HM.progH` | `Stage1SoundT4R` | the same |

* `F2RS1`: one file a record, in most of them 5 leaves.
* `F2WA`: one file a record, 4 to 43 leaves.
* `CCWA.ccSL1`: 50 records of 120 leaves, one file a record. In place of `cok<i>` there are four tests `chkS0` to `chkS3`, each for the 30 leaves over one quarter of the box.
* `CCWA.ccS001s` and a part of `CCZ3`: records with so many leaves that they stand in several files. `CCZ3.z3a.M107b` holds the record alone; `CCZ3.z3a.M107p0`, `CCZ3.z3a.M107p1` and so on import it and hold its leaves in parts.

A name consists of the package, the batch and a number for the record, for instance `F2RS1.FCG3.M17`.

## Where they come from

A search cut the records until the test passed on every leaf, and a program wrote the result as Lean text. The search is not part of this folder. The tables are the result of its calculation, so the texts themselves are the honest form of this part.

## Compiling

`lean -DElab.async=false -o X.olean X.lean`, with the compiled files that a text imports on `LEAN_PATH`. While Lean compiles such a file it reads only the files that it imports and starts no other program.
