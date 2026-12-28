# Kills and links of one curve

A program with its tables. It writes 67,012 Lean files, all modules `MF2M.<package>.K<number>` and `MF2M.<package>.L<number>`, byte for byte. They are used in input 3, below the theorem `CoreTopFinalV41`.

## What a file says

A *tube* is a certified family of solutions of the equations over a small box in three real parameters: eight polynomials of degree at most six with complex coefficients, and a radius for each. The tubes here follow one curve in the boundary of the problem and have the sign "minus" (`.D1 false`). They stand in files of their own (`P55L`, `P55N`). To exclude an end of the curve one shows for each tube that the solution, once lifted, cannot satisfy two more equations. The tube is then *dead*.

* `K` files (43,868): up to eight records each. `r<n>` holds the digits of one tube, 84 coefficients a polynomial in one large integer, 80 bits a coefficient. `t<n>` is a tree that cuts the box into halves; each of its leaves names, for both lifts, either a half plane or one test for each of six labels, with the integers of that test. `r<n>_ok` says that the test `MF2M.V3.chk3` (or `chk3B` for a slanted box, whose direction is `d<n>`) is true; the kernel computes it (`by decide +kernel`). In four small packages it is the first version of the test, `MF2M.chkH`.
* `L` files (23,144): the same for the tubes at the constants of their own files. `.._rec` compares the digits of the record with those of the tube, `.._agr` compares the boxes and radii, and `.._killK` (or `.._killBdK`) is the statement that the tube is dead.

The meaning of the tests is proved once in the library modules `MF2M.BoxV1`, `MF2M.BoxV3` and the files below them.

## How to call it

```
bash make.sh MF2M.LSB565m.K0000 OUT
```

An `L` file takes a tenth of a second, a `K` file half a second to some seconds; the first call for a `K` file compiles the tube program (5 seconds). It needs Python 3 (no other library), zstd, and for the `K` files g++ (C++17, x86-64, with libquadmath). The program reads nothing but this folder.

## The tables

* `data/kills/<package>.tsv.zst`: one line a record: file, head, number, tube, eight radii, tree, direction. The tube is named by its file and its number there; for 448 of the 226,274 records no link names a tube, and these lines hold the digits themselves.
* `data/links/<package>.tsv.zst`: one line a tube: file, form, head, name, tube, kill file, number of the record there, further imports.
* `data/tubes`: the tables of the 196 groups of tubes that are read here. They and the program `program/tubes` are copies out of the folder `tubes-out-of-boxes-and-rough-zeros`, which writes all tubes of `P55L` and `P55N` and describes them; the copy has one more mode, `digits`.

## Where the numbers come from

The digits of the tubes are computed from their boxes: `program/tubes` prints the eight polynomials of every tube of a file, and `program/kill_text.py` puts them into the text. All this is whole-number arithmetic, or arithmetic with 33 or 66 digits, so every x86-64 processor gives the same bytes.

The trees were found by a search that runs the same integer arithmetic as the Lean test and takes the directions of the half planes from small linear programs. The search is not in this folder; its result is the table.

## What was compared

Every one of the 67,012 files was written by this program out of these tables, and its SHA-256 is the one in the list of the Lean sources.

## What Lean reads

Only the imports: the library modules and, for an `L` file, the `K` files and tube files that it names. Options: `--threads=1 -DElab.async=false`.

The first comment of each file names the program that wrote it, or its first writer, by short names. These names have no other meaning. They stay because Lean keeps such a comment inside the compiled file.
