# Pairs of solutions that come close: certificates over regions of a cell

This folder writes 145,626 Lean files: all modules in the list of the proof whose names begin with `GP3F.KG3`, `GP3F.KG4`, `GP3F.KL4`, `GP3F.QRP` or `GP3F.QG5`. They are used in input 3. Another 47 small files of the family are not made here: 44 with the boxes of the cells are in the folder `closings-of-pairs-on-regions`, three lemma files in the library.

## What the files say

In a cell of the masses some solutions of the equations come so close to each other that they cannot be followed one by one. They are followed as a pair: `X1` or `X2` and the other coordinates of both are written as `c + d h` and `c - d h` with `h^2 = H`, and the 11 numbers `H, c, d` are the unknowns of a system that has no trouble where the two meet.

A *certificate* `c<i>` belongs to a box of three parameters. It holds a centre `X` (11 polynomials), an approximate inverse `Y` of the matrix of derivatives (121 polynomials) and 22 radii. The kernel checks that over every point of the box the system has exactly one solution within the radii (`c<i>_ok`), that both members of the pair lie in stated rectangles (`m<i>_ok`), and on which side of a branch they are; the lemma `l<i>` puts this together.

| modules | number | content |
|---|---|---|
| `GP3F.KG4.<pair>.M<j>` | 65,550 | 12 certificates of a pair on a region; where a `KL4` file of the same name exists only the lemmas |
| `GP3F.KL4.<pair>.M<j>` | 43,926 | the numbers and the kernel checks of such a file over a small library, so that they need little memory |
| `GP3F.QRP.<pair>` | 19,514 | the boxes of a region, the tree of halvings, and the statement on every box (`leafG`, `tree_ok`) |
| `GP3F.KG3`, `GP3F.KG4` with `_g0_` | 16,172 | the same certificates for eight large groups of pairs over a whole cell |
| `GP3F.QG5.<group>` | 464 | these groups joined, three of them in parts `A`, `F<k>`, `D`, `L<k>` |

The name of a pair: cell, class, block, the region as a path of halvings (axis, half), the two solutions, and the first digits of a checksum of the search's files.

## The program

`program/make_module.py` reads the entry of a pair in a table of `data/` and prints the file. The table holds for a certificate the path of its box, the earlier certificate from whose solution Newton's method starts (or a start value of 7 bits a number), a list of corrections in the last digit, and a few small numbers. The rest is computed.

* `program/series.cpp`: Newton's method in double precision finds the solution at the middle of the box. Then both blocks `X` and `Y` are computed as truncated power series in whole numbers at 2^-64 (or 2^-80) and rounded, with the very operations of the Lean library. A few of the 6,688 coefficients of a certificate, in badly conditioned cells some hundreds, depend on the last bits of the start; nearly all of them are off by one unit, and the stored corrections put them right. The radii follow from the corrected blocks. Systems of equations: `program/systems/`.
* `program/taylor.py`: the Taylor models of the library in Python's whole numbers. `program/members.py`, `program/direct.py`: the boxes of both members. `program/rows.py`: the small register programs of the checks, copied from the Lean sources. `program/texts.py`: the texts. `program/tables.py`: the tables; its head says how they are laid out.

The two places with floating point, the start and the size of the radii, are written out in single IEEE operations (`+ - * / sqrt fma`, compiled with `-ffp-contract=off`), so every processor with a fused multiply-add (since about 2013) gives the same bits; four builds from `-O0` to AVX-512 were compared byte for byte. No statement rests on them: if a digit came out otherwise, the text would have another sum, and whether it proves anything is for Lean to say.

## Use

    bash make.sh GP3F.KG4.c325_k1_1_r011121011121212001_g199_205_206_212_ed349e34.M0 OUT     one file, a few seconds
    bash make.sh --blocks                 the names of the tables in data/
    bash make.sh --all c325_k1_1 OUT 16   all files of one table with 16 processes
    bash make.sh --sums c325_k1_1 16      module and SHA-256 of its text for all files of a table, writes nothing

It needs Python 3.9 or later without further packages, the program `zstd`, and a C++ compiler (`g++`, or the one named in `CXX`); `program/series.cpp` is compiled once into the folder for temporary files. If the package python-flint is there, its long whole numbers are used: the same results, two to three times faster. All files together are some 96 GB. They take about 30 processor hours with python-flint and two to three times as much without it. Nothing outside this folder is read.

## Where the data come from

A search in ordinary arithmetic followed pairs of solutions over the regions, cut a box where the test failed, and wrote the certificates that passed. The tables in `data/`, one for each cell, class and block, were read back out of the finished Lean texts. They keep what the search decided: the boxes, the degrees, from which solution to start, which of two denominators, and the last digits that rounding left open. How much a certificate takes depends on how well the system is conditioned: 12 to 50 bytes in most tables, 130 to 800 in five others, and almost 6,000 in `c285_k1_1` and `c285_k2_1`, where the inverse has entries of size 10^7 and nearly every coefficient differs in its last digits. The finished certificates would be some 50 GB.

`program/tables.py` explains the layout at its beginning. The table `c285_k1_1` keeps two of its streams of numbers under a mask, because plain they happened to spell words that a search for names and addresses reports.

## Same bytes

126,112 of the 145,626 texts are those of the published list, with its SHA-256 sums. The other 19,514, the files `GP3F.QRP`, get a *neutral head*: one line of the comment at their beginning stands in the place of another, nothing else is changed. Lean keeps this comment inside the compiled file, so the compiled file of such a text has another sum than the one of the proof; its definitions and theorems are the same, each on the same line as before (counted for all 19,514). `data/new_sums.tsv` names them, with the sum of the published text and the sum of the text as this folder writes it (`sums-of-new-heads.tsv.zst`: the last of these alone).

How this was tested: an independent run of this folder alone, on another machine, wrote all 145,626 files, and every sum is right: 126,112 against the published list, the 19,514 files with a neutral head against `data/new_sums.tsv` (with their old heads they have the published sums). That run used python-flint; some hundreds of files were also written with plain Python, with the same sums. If one correction, one stored choice or one edge of a box is changed by one unit, exactly the files that hold it get another sum. (The file `A` of the group `c365_k2_2` needs a greater recursion depth than all others; its table says so.)

The heads of the other files name, by a short name, the program that wrote them first (`program/heads.json`). These names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

    lean --threads=1 -DElab.async=false -o GP3F/X.olean GP3F/X.lean

with the imported files on `LEAN_PATH`. While Lean compiles such a file it reads only the files that it imports and starts no other program. A kernel module with 12 certificates took some two to five minutes on one processor.
