# Corner certificates over divided rectangles

This folder writes 61,630 Lean files, all modules `MinkW1C.<family>.<..>`. The 17 modules `MinkW1C.Corner..` that were written by hand are in the library. The files are used in input 3, below the module `HREST.ClosedAllV1`.

## What the files say

The modules `SPS13LO.Corner..` hold certificates near a corner of the parameters. Each one, called a parent here, encloses the solutions of a system of equations in seven complex unknowns, over a small rectangle of a complex parameter `a2`. **The files here prove that what a parent encloses cannot belong to positive masses.** In detail: take any `a2` in the rectangle and any solution of the equations in the parent's box whose first two unknowns `rho2`, `rho3` are real. The block of six-body data that is formed from it, and its mirror image, is dead (`RCLOC.BlockDead`): it cannot satisfy its relations and have a ratio `bm5 / bm1` of masses that is real and positive (`r5` is the real part of this ratio). The family decides for which of the two lifts `sigma` this is stated: for both in most, for one in the families `HS..` and a few others. Some families state it only for the blocks with 1 <= rho2 <= rho3, with any further condition `W` on these two numbers.

For the proof the rectangle of a parent is divided into S x S equal parts, with S from 2 to 128, and over every part a narrower certificate, a record, is checked in Lean's kernel (`by decide +kernel`).

| file | number | content |
|---|---|---|
| `..K<number>` | 48,872 | the records, one long number each, with their checks; for a parent in few parts also the cover of its rectangle |
| `..Q<number>_<parent>_<block>` | 3,708 | the cover of one block of 32 x 32 parts, for parents in 64 x 64 parts or more |
| `..D<number>` | 8,543 | the result for each parent, from its K and Q files |
| `..C<number>` | 469 | the statement for blocks with 1 <= rho2 <= rho3, for parents whose boxes lie outside of this range, so that no record is needed |
| `CEn.P..`, `STb.P..` | 38 | parents that keep some parts: outside of a list of rectangles every block is dead (`STb`), and in each part of these rectangles the solution is enclosed (`CEn`) |

## How to call it

```
bash make.sh MinkW1C.CT1.G00.K0043 OUT      # one file, some seconds
bash make.sh @NAMES OUT                     # all files that NAMES names, one a line
bash make.sh --plain OUT                    # the 12,720 files without long numbers, some minutes
bash make.sh --all OUT                      # all files: 213 GB, some 50 processor hours
bash make.sh --list                         # only the names
```

It needs Python 3.8 or later, the program `zstd` and a C++17 compiler. `program/records.cpp` is compiled once into `OUT/.build` and makes the long numbers, some ten milliseconds each; at the start it makes six numbers whose sum is known. Without a compiler, or where these six come out with other digits, or with `RECORDS=-` in front, `program/numbers_of_parts.py` makes the same numbers in Python (with mpmath and sympy), some minutes a file. `JOBS=<n>` in front sets how many processes run at a time (8 if not given). Nothing is read outside this folder (`INPUTS.tsv`: none).

## Where the numbers come from

There are 14,224,248 long numbers of up to 14,186 digits; as texts the files take 213 GB. `program/numbers_of_parts.py` calculates each of them from its parent (`data/parents.tsv.zst`) with the program that found it (`corner_polyc_v4.py` and the modules it loads, unchanged but for their comments and for the three places where they used numpy). `program/records.cpp` does the same steps in C++, some sixty times faster, with the same digits. Nothing about a number has to be believed: Lean checks every record, and a wrong one would be refused.

**The last digits.** Each record holds an approximate inverse of a matrix, calculated in double precision and then cut at 2^-40. When the numbers were found this was done with numpy, and its last digits depended on the processor: 50 families were written on processors with AVX2, 35 on processors with AVX-512. Where the cut falls between the two, the number is another one, and the file has another sum. So `program/plain_matrix.py` (and `records.cpp` after it) writes out both kinds in single operations, and `data/families.tsv` says which one a family needs; numpy is not used, and no setting is needed.

Which kind a family needs was settled file by file. In the 22 families `HU..` every number comes out differently in the two kinds (asked for one number of each of their 38,916 K files), so the one right number of each file, see below, settles it. In the other families often only one number in some hundred differs. There, for every parent in every file with numbers, the numbers were asked one after the other until one differed, and this one was calculated in both kinds and compared with our text: 42,159 pairs of file and parent, 39,035 of them with such a number, and in every family all of them name the same kind. Where a file has no such number, both kinds give it.

Tried on Linux with processors of AMD and of Intel (x86-64), with Python 3.14.4 (glibc 2.43) and Python 3.13.5 (glibc 2.41), mpmath 1.3.0 and sympy 1.14.0. A Python before 3.13 has no `math.fma`; the program then forms it with exact fractions, a little slower, with the same digits. On another kind of machine, for instance ARM, some numbers may end in another digit, because compilers and C libraries there join or round single steps in another way; such a file has another sum.

## Same bytes

The 12,720 files without long numbers (D, Q, C) were written with this program and compared with the published list of SHA-256 sums of the Lean texts: every one is the same. The other 48,910 files (K, P) were written with a fingerprint in place of each of their 14,224,248 numbers and compared with our texts: every one is the same. With the numbers as well, all 48,910 files were then made whole by the compiled program and compared: every one is the same. 2,699 of them, of each of the 85 families, were also made whole in Python alone, with the same sums.

The heads of the files name the programs and the makers that wrote them first, in short names without any other meaning. They stay because Lean keeps such a head inside the compiled file, and with other words the compiled file would not have the published sum.

## Compiling

`lean --threads=1 -DElab.async=false -o X.olean X.lean`, with the files that it imports on `LEAN_PATH`: the K files of a parent in their order, then Q, then D. While Lean compiles such a file it reads only the files that it imports and starts no other program.
