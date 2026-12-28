# links-of-big-and-small-tubes

Lean texts of 151,668 files of package P55XI, all used in input 3.

## What the files say

A tube is a box in three real parameters with polynomials for a solution over it and radii around them (packages P55L and P55N, folder tubes-out-of-boxes-and-rough-zeros). The files here prepare such tubes for the tests of other packages, and tie a tube over a large box to the tubes over finer boxes inside of it:

- `r<k>_S`, `r<k>_T`, `r<k>s0`, `r<k>s1`, ..: records of a tube: its box, its radii, and the digits of its polynomials, one long number for each
- `.._rec`: the kernel test that the digits are those of the tube named in the line
- `.._inc`: the kernel test that a finer tube lies inside the large one
- `r<k>_cv` and `r<k>_cov`: a tree of cuts of the large box, each leaf of which names a finer box, and the kernel test that the finer boxes cover the large one

What the tests mean is proved in the library (Q12R). The files of package P55XV join the results.

## Use

    bash make.sh P55XI.LW10o.I1926 OUT

The texts of the tubes that a file compares (packages P55L and P55N) have to stand in OUT first; the folder tubes-out-of-boxes-and-rough-zeros writes them. When one is missing its name is printed. For this example:

    bash ../tubes-out-of-boxes-and-rough-zeros/make.sh P55L.LW10.Am7_m3_22_b11.S10 OUT

For many files write the groups of tubes once (its make.sh takes P55L.LW10 as well). The tubes for the two files in samples/ lie in data/example, so these two can be tried at once. Python 3 and the program zstd are needed. No network.

## How a text comes about

data/00.zst to 63.zst hold the texts without everything that stands in the tubes already; the group (the second part of the name) decides the portion (program/links.py, shortened). In place of a record stands `@N<name>` (the record names the lists of the tube), `@R<name>` (it writes them out), or `@D8` for the digits alone. The program takes box, radii and polynomials out of the text of the tube and writes them in the form of the record: every polynomial as one number with a fixed width for each coefficient.

Some tubes are kept in a long form: their text gives only the start, and Lean computes the polynomials by Newton steps when it reads the file. For these the program makes the same steps in the same whole numbers (program/newton, the equations in data/equations.json). A C compiler, when there is one, makes them faster.

So every text is the same on every machine.

## What was compared

All 151,668 texts were held against the published SHA-256 sums, and all are the same. They were not all written by one edition of this folder:

- 149,772 files come from one run with an earlier edition. Its tables are the ones that lie here, and so are the functions of program/links.py that form a text; what changed since is where the program looks for the tubes of the two samples, and that a finished file is put in its place in one step.
- The 1,896 files of the table data/00.zst were written again with `bash make.sh` from this folder as it lies here. One record of that table (r31990_T of P55XI.LSB590p.I31989) had to be written out after the first run, which could not make this file: its tube is computed with equations turned into a slanted direction, which this program does not know.

The tubes (677,380 files) were written each time by the program of the folder tubes-out-of-boxes-and-rough-zeros, in the first run by an earlier edition of it. Python 3.13.5, processors of two kinds.

## Time

Some hundredths of a second for a tube of the usual form, .2 seconds for one of the long form.

The first comment of each file names the program of its maker by its short name. It is stored in the compiled file and was left as it was.
