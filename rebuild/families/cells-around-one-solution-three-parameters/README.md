# Cells around one solution, three parameters (kinds S716JD.Z.*.P<k>, JDPK.Z.*.P<k>)

What such a file says. In a chart of the central-configuration equations (ten complex unknowns, three real parameters) one
file holds up to twelve cells, mostly four. A cell is a box of the three parameters together with a polynomial centre of degree 6 for each unknown.
* `row` (a Krawczyk test, decided by the kernel): at every point of the box exactly one zero of the ten equations lies in the rectangles around the centre
  with the half widths `radN` (real and imaginary part), and it lies in the smaller rectangles `rinN`. `cell` is this tube as an object.
* `killed`: for every mass of the region whose parameters lie in the box, this zero fulfils three real inequalities (`TriHoldQ`), by which it drops out later.
The files of trees over these cells (S<j>, Q<j>, Tree) are not here: they are short and go out as texts.

What the program does. `make.sh MODULE OUT` writes the Lean text of one file, byte for byte as it was compiled, and compares its
SHA-256 with `data/sums.tsv.zst`. A text of about 1 MB is put together from
* `data/frames.zst`: the text without its long numbers (names, boxes, radii, theorem lines), marks where numbers belong;
* `data/starts.txt.zst`: for every cell the start point of the search, ten complex numbers (20 doubles, in hexadecimal);
* the numbers themselves, which are computed: Newton's method from the start point at 9 x 9 x 9 points of the box, a least-squares fit
  of degree 6 for the solution (`cenSt`) and of degree 4 for the inverse of the Jacobian matrix (`ySt`), rounded to whole
  multiples of 2^-64 and packed, one integer a polynomial (`program/cells.py`, charts in `program/charts`);
* `data/differences`: for 27,432 of the 148,598 cells one small whole number for each of these numbers (see below);
* the tables of `D`, a whole-number function of the numbers before (`program/text.py`).
For 722 cells no start point was kept, and for 73 it does not give the digits back; the numbers of these 795 cells stand in
`data/saved.txt.zst`.

The proof does not depend on how the numbers were found: Lean checks `row` and `killed` from the numbers in the text. This folder
shows where the numbers come from and lets every text be made again. The search that cut the parameter region into these boxes is
not in the folder; the boxes stand in the frames.

What repeats to the byte, and where. The fit is done in double precision, so the last digits depend on the steps that the linear algebra library takes, and it chooses them by the
processor. The program always asks for the steps for AVX2 (OPENBLAS_CORETYPE=Haswell, OPENBLAS_L2_SIZE=512), which every x86-64 processor with AVX2 and fused multiply-add has (most since 2013 to 2015). The numbers of
120,371 cells are what comes out. 27,432 cells were searched on processors with AVX-512; there the numbers in the text differ a little (in the middle by some 10^-16), and `data/differences` holds the difference, so these files too come out with the same bytes
on every such processor. With other last digits Lean would refuse some of these files, because the radii in the frames were chosen for the numbers in the text.
The digits come from the linear algebra library inside the numpy wheel (numpy 2.5.3, OpenBLAS 0.3.34), not from the C library. Another version of numpy may round
differently; `make.sh` then says OTHER SUM.

Needed: `python3` with numpy 2.5.3, the program `zstd`, and an x86-64 processor with AVX2 and fused multiply-add. No compiler.

Time: about 4 s for one file with the reading of the tables, 1.5 s for each further one (one processor). `bash make.sh check OUT 64` makes all 35,481
files, writes only their sums to OUT and compares each. This was done with the folder as it is: 35,481 of 35,481 right, in 11 minutes with 80 processes, with all AVX-512 routines switched off.

A file needs nothing outside this folder to be written (INPUTS.tsv: none). To compile it, Lean 4 needs the library files it imports
(`JDPK.*ChkV1` and below). While it compiles, a file reads and starts nothing.
