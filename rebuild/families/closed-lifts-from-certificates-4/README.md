# Closed lifts of stored certificates, on finer certificates of the parts (fourth part)

Each stored certificate describes a solution of six equations in six complex unknowns over a small box of three positive parameters: over every point of the box there is one inside a tube around a stated centre. It has two lifts, A and B; in lift B three coordinates (`d12`, `d13`, `d23`) have the opposite sign. A file of this folder says for one or several such lifts that they are closed over the box: every end of a curve of solutions whose point belongs to this lift satisfies the relation `Red9At`, apart from three kinds of ends that other files treat (`CBG1.AnyIso`, `Rc0cR1.MonoACond`, `RG.EqCubesAt`). `GBR9.Red9At` is an implication that ends in `False`: with positive masses and the further properties that its premises list, there is no such end. The file says nothing about other solutions over the same box. In the words of the library this is `RG.RestBoxKillAll (DQ1bBK.DFR.CellDF MixTMCert<name>.c<k>_data false)` for lift A, with `true` for lift B; the set `CellDF` holds the points over the box whose coordinates are this lift of a solution inside the tube. The theorems are called `kill`, one for each lift. The box is cut into parts, and most parts have a finer certificate of their own.

## How a file is written

    for f in certificates_*.tar; do tar -xf "$f" -C data; done
    bash faster.sh
    bash make.sh SMKF214.G012 OUT

The first line is optional, the faster way for many files: without it, `make.sh` takes the one block that a call needs out of the `.tar` that holds it (the blocks of the samples lie in `data/` already). The second is optional: it compiles two small C sources for long products, with the same integers. `make.sh` writes the Lean text of one file, byte for byte, and holds it against its SHA-256 in `data/files.tsv`; for a part of a long lift it writes all files of this lift.

## What the program does

The certificates are not searched again: they are the finished results of a search and stand in the data.

1. `data/files.tsv` leads from the file to its lift file, `data/lifts.tsv` from there to the block of certificates.
2. `program/finished/write_lifts_a.py` or `write_lifts_b.py` (the same program with other names for wide radii) prints the text. From the start values in the certificates it computes the centres that the text holds as numbers, with whole numbers only.
3. `words_first.py` writes the computed proofs as `by fast_decide`, and `words_second.py` puts `by fastk` in place of it at some tests, with the import line that this needs. The second pass exists in four editions; the tables say for every file which ones it had: `0` none, `1` to `4` one of them, `14` first 1 and then 4.
4. `cut_long.py` cuts a long lift into files `G..P01`, `G..P02`, .. and the file `G..` that joins them.

`program/write.py` calls these steps. `program/lib/` holds the modules that the finished programs load; most of what stands in them serves other families of files.

## What the programs need

Python 3 with numpy, mpmath, sympy and python-flint (used here: Python 3.14.4, numpy 2.5.3, mpmath 1.3.0, sympy 1.14.0, python-flint 0.9.0). No network; `make.sh` reads nothing outside of this folder (`INPUTS.tsv`).

## Data

* `data/files.tsv`, 15,592 lines: file, its lift file, the editions of the second pass (step 3), the SHA-256 of the text.
* `data/lifts.tsv`, 12,907 lines: lift file, package number, number inside the package, block of certificates, form of the cut (`-` for none), editions of the second pass before the cut, edition of the writer (`a` = `write_lifts_a.py`, `b` = `write_lifts_b.py`, `c` = `write_lifts_a.py` with the name that this program had at that time in the head, `d` = the same with the name before that), length of the parts in estimated seconds.
* `certificates_1.tar` to `certificates_2.tar`, 2.3 GB: 595 blocks, one line a lift file, with the records of the certificates of its boxes and, for each lift, all parts of the box: path, certificate (box, start values, radii), tree and test data.
* `names/`: the 12,906 files that hold whole lifts or join their parts, and the 2,686 files with parts.

12,980 files are named `SMKF..`, 2,612 are named `SMKS..`; 11 lift files are cut into parts. The other files of these two families stand in the folders with the same name and another number, and a small rest as texts.

## How it was checked

Every one of the 15,592 files was written once out of this finished folder by the functions of `program/write.py`, and has the SHA-256 of the list of the Lean sources (the finished programs were loaded once for many files, and the two C sources of `faster.sh` were compiled). 60 files, drawn by lot over editions, cuts and passes, were written by `make.sh` itself in an empty environment. All of them came out right; 6 of the 60 were written without the compiled helper, and 6 with the settings of an older processor (no AVX-512). Seconds a file on one busy processor: about 138 with the helper, very long lifts among them (up to a quarter of an hour); about 163 without it for lifts that are not cut.

## What Lean reads while it compiles such a file

Nothing but the imported modules. The files import the certificates `MixTMCensus..` of their boxes.

## Heads

The heads of the files name the programs and makers that wrote them first. These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file. The finished programs are printed here without their comments; where one of them guards a module by a checksum, the number is the one of the module as it stands here.
