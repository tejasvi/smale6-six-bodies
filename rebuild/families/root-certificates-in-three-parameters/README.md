# Certificates for roots, pairs and triples of roots over boxes in three parameters

This folder writes 1,636,556 Lean modules of input 3, byte for byte: `FLW494.KS.*` (one root), `FLW494.K.*` (two roots together), `FLW494.KX.*` (one root at which `e`, `1 / e` or `d35` passes through 0) and `FLW494.KT.*` (three roots together). As texts they are about 855 GB; here they are one program and one table of 8.4 GB.

## What such a file says

In the corner charts the equations are six polynomial rows in six complex unknowns `u0 .. u5` (`a, e, s, p, q, z`), with three real parameters. A certificate belongs to one small box of the parameters. It holds a Taylor polynomial `X` for each unknown, an approximate inverse `Y` of the Jacobian (polynomials too) and radii `rR`, `rI` for the real and the imaginary parts. The theorem `c<i>_ok` of a file says that a check returns `true` for these numbers; the kernel computes it (`by decide +kernel`). What follows from it is proved once, in the Lean library `FLW494`:

* `KS`, check `checkS1`, theorem `checkS1_sound`: at every point of the box there is a zero of the six rows with `a` in the rectangle `A2`, with the five values `e, s, e p, s q, e (s z)` in the rectangles `HC` (by these values roots are told apart), and with `e` and `s` not zero.
* `K`, check `checkPairHD2`, theorem `checkPairHD2_sound`: two roots together, which may meet inside the box. They are written with one `h`, `h^2 = H`: `e = m + h`, `s = s0 + s1 h` and so on; at every point of the box there is a zero of the eleven rows in `a, m, H, s0, s1, p0, p1, q0, q1, z0, z1`, with `a` in `A2`, with the coefficients of the five values and `H` in the rectangles `HC`, and with `m^2 - H` and `s0^2 - s1^2 H` not zero.
* `KX`, checks `checkX1` and `checkD1`, modules `SpecV1` and `SpecDV1`: one root at which `e` (mode Z), `1 / e` (modes I and K) or `d35` (mode D) passes through 0 inside the box, in unknowns that stay regular there.
* `KT`, check `checkT`, module `SoundTV2`: three roots together, sixteen unknowns, `h^3 = c1 h + c0`.

A wrong number would be refused by Lean: nothing in this folder has to be believed.

## How to call it

```
bash make.sh FLW494.KS.P0030_m_L159.M0 OUT      # one file, about a second
bash make.sh --all OUT 32                       # all of them with 32 processes, about 855 GB
bash make.sh --sums 32 > sums.tsv               # only SHA-256 and length of every text; nothing is written
```

It needs a C++ compiler (g++ or clang++) and `zstd`, on an x86-64 processor. It reads nothing from outside this folder (`INPUTS.tsv`: none). `make.sh` compiles `program/root_certificates.cpp` (one file, no library) into the folder for temporary files.

## Why the table is so small

A certificate is a function of its box and of one approximate root at the centre of the box:

1. Newton's method in double precision from the approximate root,
2. the Taylor polynomials `X` by Newton's method in integer arithmetic at 2^-64 (every product is the exact sum, rounded down), and the inverse `Y` in the same way; `X` is then rounded to 2^-44, `Y` to 2^-34 (where the Jacobian is large, to 2^-54 or finer),
3. the radii from the row sums that the check itself forms,
4. the rectangles, computed exactly as the kernel does.

So a line of the table has: name; head of the file; and for each certificate its place in the tree of boxes, its box, a root with nine digits (or nothing: then the root is taken from the polynomial of the certificate before it), and corrections. The corrections are needed because the numbers were first found by a search that walked from box to box: the last bit of its Newton iteration is not known any more, and at badly conditioned boxes that bit changes the last places of some coefficients. `program/root_certificates.cpp` explains the form of a line at its beginning and at the functions `difS`, `foretell`, `guess`.

The table holds 7,095,164 certificates in 1,636,556 lines. 890,027 lines are shorter than 1,000 characters. 394,872 lines, for badly conditioned boxes near the folds, are longer than 10,000 characters; they make up nine tenths of the table.

The program computes in integers and in ordinary double precision without contracted operations (`-ffp-contract=off`), so its result should not depend on the compiler or on the kind of x86-64 processor; two builds were compared, one for processors with AVX2 and one for the oldest x86-64 processors, with the same bytes. Some lines, marked `B`, use the 80-bit format of x86 for one matrix inverse, so another kind of processor (ARM) will not do for them.

## Files

* `program/root_certificates.cpp` with the ways `write`, `sums` and, the other way round, `read` (Lean text to table line).
* `data/table-01.zst` to `data/table-05.zst`: the lines, sorted by name, in blocks of 1,000 lines that can be opened one by one; `data/index.tsv`: first and last name, file, place and length of each block. The five tables (8.4 GB) are not in this folder but beside it, each a file of its own: `DATA.tsv` names them with size, SHA-256 and place; `make.sh` looks for them in `data/`.
* `data/programs/prog_*.txt`: the equations as straight-line programs: `s` single root, `m` pair, `t` three roots, `i` one unknown near 0, `k` rows scaled inside; `1` two equal masses in the core, `3` the other class. The same programs stand in the Lean library as `FLW494.ProgS1V1`, `ProgK0V1`, `ProgT1V1`, `ProgI1V1`, `ProgK1V1`.
* `samples/`: one file of each of the four kinds, as `make.sh` writes it.

## Same bytes

Each of the 1,636,556 texts was taken from where it had been compiled, held against the published list of SHA-256 sums of the Lean texts for the shorter closing text, and turned into a line of the table. Then every line was read back with the way `sums`, on processors of another make: 1,636,556 of 1,636,556 texts have the sum of the list. The finished table was compared with these lines byte for byte; it holds each of them once and nothing else.

The heads of the files name the program that wrote them first. This short name has no other meaning; it stays because Lean keeps such a head inside the compiled file.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1. What Lean reads while it compiles such a file: only its imports. Compiled here with g++ 15.2.0.
