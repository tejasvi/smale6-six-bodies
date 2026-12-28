# Cells for the light body, one labelled front (nine packages)

A program with its tables. It writes 240,915 Lean files, 47 GB, byte for byte; the tables take 414 MB. Packages: F2FEBH, NHF1, EB2LM5, VRES604C, VRSK1C, DAH1R, NSTG1EB, B0SRS, F2T0.

## What the files say

Six bodies, one of them light. The others form a certified solution over a small box of two parameters: twelve polynomials of degree two in the parameters (the real and imaginary parts of six unknowns) with radii.

* The cells: 187,154 files with 1,097,679 cells (`EB2LM5`, `VRES604C`, `VRSK1C`, `DAH1R`, `NSTG1EB`, `B0SRS`, `F2T0.EBR`, `NHF1.E`, `F2FEBH.E`, `.EBH3`, `.EBS`, `.EBS2`). A file takes one certified solution (`recP`) and cuts its box and the
  range of a real variable t of the light body into cells ("leaves", up to 304). For each cell it has a list `hs2_i` of rectangles in the complex plane, one for each of 50 to 86 values of a fixed calculation, and proves `s1_i`: for
  all parameters and all t in the cell, and for every point within the radii of the solution, these values lie in the rectangles (`Stage1SoundT4`, `Stage1SoundT4RR`, `Stage1SoundT4RRH`). The proof is a calculation of Lean's kernel in whole
  numbers (`cok_i`). A few files of these kinds hold only the solution, or join the parts of a long file.
* `F2FEBH.G`: the conclusion for one solution. The check of a final inequality on the rectangles of its cells, and with it `kill`: an end of a curve of configurations whose point lies in the set covered by the solution has the property
  that the proof asks for (`RG.RestBoxKillAll`). `NHF1.Glue`: the same for the solutions of one slab.
* `F2FEBH.S`, `F2FEBH.X`, `F2T0.ASM`: the same property for the part of one certificate of the proof that such solutions cover; `NHF1.Mem`, `NHF1.Side..`, `F2T0.SideF2`: for the sets of one certificate or one tile.
* `F2T0.TRRRec`, `F2T0.TRRProdM`: certified solutions as packed whole numbers; in `TRRProdM` with the proof (`link`) that the solutions of a larger certificate lie within their radii.
* 27 files directly below `F2FEBH`, `NHF1` and `F2T0`: the general theorems that the others use. All conclusions named above (`G`, `Glue`, `S`, `X`, `ASM`, `Mem`, `Side..`) speak of points of the sign class "Mono" only: by the set `GaugeMonoR` (`G`, `Glue`), by the sets `F2FPartRM` (`S`, `X`) and `F2PartG` (`ASM`, `SideF2`), or inside `HvLeafKill` (`Mem`, `Side..`).

## What the program does

`data/part_*.txt.xz` keep the texts in a short form: what stands around the cells as it is, a certified solution as a line of numbers, and for a cell only its depth, its interval of t and the way in which its box lies in the box of the
solution (a path of quarters), some ten bytes. The rectangles, nearly all of the 47 GB, are computed:

1. `program/make_texts.py` finds the short form of a module and the solution, which can stand in another module (the head of a long file, or a module of packed solutions);
2. `program/hulls.c` carries out the fixed calculation (666 steps; six variants and seven lists of values in `program/calculations.json`) over the cell with affine forms: polynomials of degree 3 or 4 in the two parameters and t, plus six
   unknowns of known size, plus a remainder, all in whole numbers in units of 2^-128 or 2^-256, rounded outward exactly as the checking program in Lean does it;
3. `program/cells.py` prints the text; `program/forms.json` lists the 32 forms of statements that occur.

There is no floating-point number in the program, so the texts are the same on every machine. The search that chose the cells is not in the folder: it halved a cell until the test held. Nothing depends on it, Lean checks every cell, and the
files that draw the conclusions show that the cells cover the box. The files without cells stand in the tables as they are.

## Use

    bash make.sh DAH1R.RP00.M297 OUT
    bash make.sh check OUT 64

`python3` (tried with 3.9 and 3.13, its syntax is that of 3.8; nothing beside its own library), `gcc` and the GMP library with its header (package libgmp-dev). The C program is compiled at the first call. A cell takes .1 to .3 s, a file with 64 cells some 10 s; all files
59 hours of processor time, 43 minutes with 100 processes side by side on 96 processors. The program reads nothing outside this folder.

Result: all 240,915 files written with this folder, every sum right. (One table, `data/part_85.txt.xz`, was exchanged after the first run, in which 50 files of it lacked their last line; its 1,819 files were written anew with the table that lies here,
all right.)

## Heads

`data/new_sums.tsv` names 6,180 files whose comments were cleaned after the proof was compiled (names of programs, places and hours of our own work; the number of lines is the same, the code is untouched): module, SHA-256 of the text as
it is written here, SHA-256 of the text as it was compiled. All others have the sum of the compiled text. The comments at the head of the files name the programs that printed them; these short names have no other meaning.

## Compiling

A file reads nothing but its imported modules and starts no program. A file with many cells takes the kernel up to two hours.
