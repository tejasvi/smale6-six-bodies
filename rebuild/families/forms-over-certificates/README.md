# Simple forms of the certified solutions: LinCore, QuaCore, ChartCore, PaiCore

A certificate of the proof fixes one solution of a system of equations over a small cell of three parameters rho2, rho3, t: polynomial
centres and certified distances, as whole numbers. The modules that join many certificates do not read these long numbers. They read one
of four short forms, and the modules of these families prove them, certificate by certificate, for every parameter point of the cell. Below, s is
the cube root of t, and a rectangle is a centre with one radius for the real and one for the imaginary part.

* `LinCore..`   for each of the six unknowns z: 1024 z minus a linear function of rho2, rho3, s lies in a stated rectangle (`c<n>_lf`, `c<n>_lin`);
* `QuaCore..`   the same for the first unknown, with a quadratic function of rho2, rho3, s (`c<n>_qf`, `c<n>_qua`);
* `ChartCore..` each of the five chart unknowns lies in a stated rectangle over the whole cell (`c<n>_CD`, `c<n>_in`);
* `PaiCore..`   two neighbouring solutions are written as centre + x * direction, x * x = w; for the numbers of the centre, of the direction and for w: 1024 times the
  number minus a linear function of rho2, rho3, s lies in a stated rectangle (`c<n>_pf`; `c<n>_pinA` and `c<n>_pinB` for the two solutions).

Each fact is one evaluation in the kernel (`decide +kernel`) over the certificate's own numbers. 2,183,701 modules.

## The program

    bash make.sh MODULE OUT                                     one module
    python3 -B program/write_many.py NAMES OUT TEXTS LANES      many modules (one name a line), several processes

For all modules of `LinCore`, `QuaCore` and `ChartCore` there is a second program, the same bytes some hundred times faster (it needs a C++ compiler and GMP with its header files, on Debian the package `libgmp-dev`; `write_many.py` needs neither):

    g++ -O3 -std=c++20 -shared -fPIC -o program/fast_forms.so program/fast_forms.cpp -lgmp
    python3 -B program/fast_forms.py NAMES OUT TEXTS LANES

The program is a twin of the Lean checkers in Python: the same operations on whole numbers in the same order. It reads the
numbers of a certificate, computes the polynomials, rounds the first coefficients to whole numbers, computes the remainder as
Lean will compute it, and writes the text. No search, no floating point: the texts are the same, byte for byte, on every machine.

## What it reads

1. `data/<family>.tsv.zst`: for every module the certificates that it covers, `module TAB certificates' module:numbers;..`
   (`0-3,7` = numbers 0 to 3 and 7). Which certificates share a module was decided when the proof was built; the lists say it.
2. The Lean texts of the certificates themselves, one file for a module, `A/B/C.lean` for the module `A.B.C`. They are written by the
   programs of the families `MixTMCensus..` (for `LinCore`, `QuaCore`, `ChartCore`) and `MixPairCert..` (for `PaiCore`; the lines
   `pairData` stand in the modules `MixPairCert.<name>B.DB_<nnn>`; 334 modules of `PaiCore` cover certificates with the product test, their lines
   say `SCPP.pairDataP`). The folders
   `census-certificates` and `pair-certificates` of this release hold these programs; `INPUTS.tsv` says how many files are read. `make.sh` looks for them in OUT, then in the folder that the
   variable `CERTIFICATES` names, and names one that is missing. For `write_many.py`: TEXTS.
   A certificate may stand there in either of its two forms: with the start numbers of the Newton iteration (`newton Ks ..`), or with
   the stored centre (`SWXC.V2.cX ..`, `SWXC.px ..`).
   `data/certificates` holds excerpts for the samples only: of the certificates that the samples cover, the lines that the program reads.

`program/RowsFM1.txt`, `RowsHM1.txt`, `CentreV1.txt` are lines of the library modules `MixHoTM.RowsFM1`, `MixHoTM.RowsHM1`, `SWXC.CentreV1`.

## Versions and time

Python 3.9 or later, nothing beyond its own library; the program `zstd` for the lists. On the average over evenly drawn modules .4 to .7 seconds of one
processor a module; up to a minute where the Newton iteration runs again for all certificates of a module. The lists are read in a second;
`write_many.py` reads them once.

Lean reads nothing but the imported modules while it compiles such a file.

## What does not repeat

Nothing: way `program`, the same text byte for byte. Every one of the 2,183,701 modules was written once and its SHA-256 held against the published
list: the 1,917,703 of `LinCore`, `QuaCore` and `ChartCore` with `program/fast_forms.cpp`, the 265,998 of `PaiCore` with `program/pair_forms.py`, from certificate
texts that the program of the folder `pair-certificates` had written. With the Python program besides 180 modules drawn over 177 kinds of names of all four families (every
maker's runs, both forms of a certificate) and 80 drawn evenly: the same in every case. The first comment of each text names the program under the name it had.
