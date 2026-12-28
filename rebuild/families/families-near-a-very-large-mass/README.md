# Families of solutions near a very large mass ratio

This folder writes 171,594 Lean files, the modules `PMH1T0K.F`, `.L`, `.H`, `.G`, `.N`, `.W`, `.P`, `.S`, `.SV`, `.C` and `.CP`. They are used in input 3, most of them below the theorems `killT` of the modules `PMH1T0K.WS.R<row>`.

## What the files say

Four of the six bodies, numbers 1, 2, 3 and 5, form a *block* with equations of its own (a point of the type `RG.BK`). These files are about blocks in which the masses m2 and m3 are very large compared with m1, while their difference, in units of m1, stays bounded. There the solutions of these equations, complex ones included, come in families over three real parameters; the first one is `r` = m1 / m2 or its cube root. The parameters are cut into small boxes, and for each box other files (the *certificates*, modules `W0AB.T0K..` and `W0AB.T0K5..`) enclose the members of a family over the whole box by polynomials with an error bound. The equations then also give the last mass m5, as a complex number.

A file of this folder proves for one or more such families that a test says yes, for example `killT1 .. = true`: one theorem `k<i>` a family, checked by Lean's kernel with `by decide +kernel`; a large tree of boxes is split into several theorems. Most files hold up to 16 families, a file `SV` up to 40, a file `S` up to 150. What the yes means stands in theorems of the library. It is one of two things, "size" or "closed", explained below the table.

| kind | files | families | test | theorem | says |
|---|---|---|---|---|---|
| `F` | 96,863 | first parameter `r`; single ones and pairs | `killT1`, `killT2` | `PMH1T0K.certT1_kill`, `certT2_kill` | size |
| `L` | 59,593 | first parameter the cube root of `r`; single ones and pairs | `killR1`, `killR2` | `PMH1T0K.certR1_kill`, `certR2_kill` | size |
| `S`, `SV` | 116 and 1,031 | first parameter `r`, the second unknown close to 0; bounds that hold on the whole box, no tree | `killS1` to `killS8` | `EKT0.certS1_kill`, `PMH1T0K.certS2_kill` to `certS8_kill` | size |
| `H`, `G` | 1,191 and 34 | kind `L`, single ones and pairs that the test above leaves open: the inequality in another form, or a number that is real for real masses and is not real here | `killH1`, `killH2` | `PMH1T0K.certH1_kw`, `certH2_kw` | closed, every class |
| `N` | 223 | kind `F`, single ones, with a larger share of m5 allowed | `killN1` | `PMH1T0K.certN1_kw` | closed |
| `W`, `P` | 3,047 and 881 | kind `F`, single ones and pairs: the larger share, or a number that is real for real masses and is not real here | `killW1`, `killW2` | `PMH1T0K.certW1_kw`, `certW2_kw` | closed |
| `C`, `CP` | 8,558 and 57 | groups of five families that lie close together, one group a file; `CP` are parts of 14 such files that were too large for one | `killC` | `PMH1T0K.certC5_kw` | closed |

**Size set.** A block lies in `F2HD.SizeSet (2528 / 10000)` if this is true of it (`F2HD.SizeOKb`): *if* it fulfils its relations (`RG.BK.Rel`) and m5 is a positive real multiple of m1, *then* its energy E satisfies |E|^3 (|m1| + |m2| + |m3| + |m5|) < (sum of |mi mj| over the six pairs)^3, and |m5| is at most 0.2528 of |m1| + |m2| + |m3| + |m5|. A block whose m5 is not real, or negative, lies in the set without more.

**Closed set.** A block lies in `HDFIN.KW p` if every end of a curve that has this block, six positive masses, the class `p` and 1/20 <= m4 / m0 <= 1 is excluded: a contradiction follows from the facts that the proof has shown for the ends that remain. The definition leaves out three special kinds of ends, which other theorems treat (`CBG1.AnyIso`, `Rc0cR1.MonoACond`, `RG.EqCubesAt`). The size set lies inside the closed set (`HDFIN.size_sub_KW0`). In the table "closed" means the class of the chart, if nothing else is said.

In both cases every member of the family lies in the set, and so does its partner with the other sign (d12, d13 and d23 negated).

## How to call it

```
bash make.sh PMH1T0K.F.R83.M0 OUT      # one file, OUT/PMH1T0K/F/R83/M0.lean, about a second
bash make.sh --needs PMH1T0K.F.R83.M0  # the certificate files that it reads
bash make.sh --all OUT 32              # all files with 32 processes, 14 GB of text, some 18 processor hours
bash make_many.sh NAMES OUT 32         # the files that the file NAMES names, one a line
```

Python 3.12 or later without further packages (we used 3.13 and 3.14; since 3.12 Python adds floating point numbers with a correction, and the direction of a cut can hang on the last digit). Nothing is started and nothing is read from the network.

**The program reads Lean texts of another family.** A file of this folder imports the certificates that it speaks of, and the program reads their numbers out of the texts `W0AB/T0K/<name>.lean` (kinds `C`, `CP`: `W0AB/T0K5/<name>.lean`). It looks for them below OUT, then below `data/`. They are needed to compile the file as well. These texts come from the folder `certificates-of-the-fold-rows` and have to stand in OUT first: 256,646 files `W0AB.T0K` and 8,552 files `W0AB.T0K5` (`INPUTS.tsv`; `make.sh --needs` names those of one module). Six more files `W0AB.T0K5`, which that folder does not write, lie in `data/`: `R793K46`, `R793K63`, `R793K83`, `R793K89`, `R96283K1` and `R980293K392`, each read by one file of the kind `C`. If a text is missing, the program names it; `--all` and `make_many.sh` still write all files that do not need it, and say at the end how many are left. The certificate texts of the three samples are in `data/` too.

## What the program does

1. It reads the certificate and holds one of its printed numbers against the value that it calculates, so that a wrong reading stops it.
2. It prints the polynomials of the certificate in degree 4 with the distance of the rest.
3. It searches the tree of boxes: a box that does not pass the test is halved. The tests are written as in Lean, in whole numbers, and give Lean's answer bit for bit. Only the direction of the next cut is chosen with ordinary floating point numbers, by quotients and a sum. For the kinds `C` and `CP` there is no search here: their trees, found by a search that is not part of this folder, stand in `data/five.tsv.xz`. Lean checks every small box again, and a wrong tree would be refused.
4. It prints the text.

`data/table.tsv.xz` says which certificates stand in which file, `data/five.tsv.xz` the same for the kinds `C` and `CP`. `program/kill_files.py` and `program/five.py` explain the fields at their beginning.

## Same bytes

Every one of the 171,594 files was written anew with this program and these tables and compared with the published list of SHA-256 sums of the Lean texts: all are the same.

Nothing in the texts depends on the machine, the time or the order.

The heads of the files name the programs that wrote them first (`pmHoles1 t0print_v2.py`, `generator of escKleaf6` and similar). These short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

`lean --threads=1 -DElab.async=false -o M0.olean M0.lean`, with the files that it imports on `LEAN_PATH`. Lean reads only the files that it imports and starts no other program. In 13,154 compiles that we timed (kinds `F` and `L`) a file took 41 seconds on one processor on average, the longest 18 minutes, with 3 to 5 GB of memory.
