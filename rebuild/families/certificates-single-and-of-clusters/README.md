# Certificates of single solutions and of clusters

16,635 Lean files of input 3: 3.5 GB of text out of 104 MB of data.

**What the files say.** A chart of the masses has three parameters and as many equations as complex unknowns: six for one solution, 11, 16 or 26 where solutions come close to each other and are followed together. The equations are written as a program, in the file itself or (`H17PD`) in the library. A certificate belongs to a small box of the parameters: the solution as power series in the parameters, one for each unknown (`X`), the inverse of the Jacobian along it as power series of degree 3 (`Y`), and radii (`rR`, `rI`). The kernel computes that the test `checkE` is true. From this follows (`MixTMS.checkE_sound`, in the library) that at every point of the box the equations have exactly one solution within the radii.

| files | number | certificates in a file | unknowns | degree of `X` | |
|---|---|---|---|---|---|
| `ZC13H1B.SD8..` | 4,283 | up to 8 | 6 | 5 | every series packed into one number (`H17ZPack.DecV1.decT`) |
| `ZATL.ZXH..` | 7,245 | 1 | 6 | 5 | |
| `H17HG..`, `H17HX..`, `H17HY..` | 1,056, 28, 3 | up to 11 | 6 | 7 | over the parts of a larger box |
| `H17GN..` | 14 | up to 22 | 6 | 5 | |
| `H17PD.D..` | 1,047 | 1 | 11, 16 | 5 | clusters, the equations in the library |
| `SCLK.N..`, `H17CX..` | 876, 51 | 1 or 2 | 11, 16, 26 | 5 | clusters |
| `ESCCL.D..`, `H17CL.D..` | 976, 1,056 | 1 | 11, 16, 26 | 5 | clusters, the numbers alone, without the check; the files that read them (`ESCCL.L..`, `H17CL.L..`) prove what they need |

The files hold 48,169 certificates in all. The other files of these packages (closings, joins) are not made here.

## How it is called

    bash make.sh ZATL.ZXH.D00077L1K02 OUT

writes `OUT/ZATL/ZXH/D00077L1K02.lean`. It needs `python3` with its standard library (`PYTHON=..` names another one) and a C compiler, nothing else; it reads nothing outside this folder (`INPUTS.tsv`: none). A file takes two to four seconds. With `all:` in front of a beginning of names it writes all files that begin so, for instance `all:H17HG.P2b_R_M_TM`.

**What is computed.** The numbers came out of a search in double precision, rounded to whole multiples of 2^-64. The start points of the search were not kept, and the last places of the series `X` depend on them. So the program computes the true series from the box and a rough start (12 bits a number) and corrects it by the stored differences. `Y` is computed from the `X` of the text by the same operations in the same order as it was made, and corrected in its last places. A certificate takes 1.0 to 1.4 KB of the tables with six unknowns and some 16 KB with 26, in place of 42 and 500 KB of text.

* `program/framed_texts.py`: reads the tables, computes the series and puts them into their places in the text.
* `program/codec.c`: prediction and stored differences (an adaptive arithmetic coder).
* `program/series.c`: the two power series, in double precision with a fixed order of the operations.
* `program/numbers.c`, `program/fused_exact.h`: the inverse of a complex matrix in a fixed order of the operations.
* `data/index.xz`: the table of every module; `data/texts/<table>.xz`: two lines a file, a head (name, degrees, SHA-256, the text without its series) and the coded numbers.
* `data/charts.json`: the equations of the four charts that stand in the library.

## The same bytes on every machine

`series.c` and `numbers.c` do every step in one fixed order with the fused multiply-add (`fused_exact.h` works it out where a processor has no instruction for it), so nothing depends on the processor, on a library or on its version. Every text is held against its recorded SHA-256 before it is written; if a compiler changes the order of the operations, the program says so and stops with code 3.

**Neutral head.** The head of a text (`/-! .. -/`, a comment that Lean stores) names its maker and the certificate files. In the 31 files `H17HX..` and `H17HY..` some words on how the work was divided stood behind the date; they are taken out, the number of lines is the same. `data/new_sums.tsv` gives the SHA-256 of these texts as they come out here and beside it that of the text which was compiled.

**Tested.** Every one of the 16,635 texts was made with this program on an Intel processor (Sapphire Rapids, Python 3.13.5) and has the listed SHA-256 (the 31 of the section above with their old head). The tables had been made, and each text printed from them, on an AMD processor (Zen 4, Python 3.14.4). 74 texts, one of every kind, were made once more with the instructions AVX, AVX2, AVX-512 and the fused multiply-add switched off, as on a processor of 2008: the same bytes.

## Compiling

Lean 4.35.0. A file reads nothing but its imported modules. The head of a text names its first maker, the writing program and the certificate files in short; these names mean nothing beyond that.
