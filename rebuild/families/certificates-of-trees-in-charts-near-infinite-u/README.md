# Certificates of trees in charts near infinite u

A program with its tables. It writes 13,277 Lean files, all of them below the closing files of input 1: 0.65 GB of texts out of 4 MB.
**Neutral head**: the comment at the beginning of a text as it was compiled named programs and folders of ours; here a comment says in the same number of lines what the file is. A plain
comment is not stored in the compiled file. `data/new_sums.tsv.xz` has for every module the SHA-256 of the published text and that of the text as this folder writes it.

## What the files say

A point (`NSDFormPoint`) is a solution of the equations of this part of the proof; mu2, u, P and Q are four of its numbers, the first one real, the others complex. Near infinite u it is
described by three real numbers, mu2 = s^-6 and 1/u = (3/20) t^3 e^(i psi) with s, t > 0 (`UinfAt`), and a complex number Y = P/t. A box is a row of ten whole numbers, two ends (in units
of 2^-40) for each of s, t, psi and the two parts of Y.

The statement about a box (`KT B`): no point outside a certain region (`RegT`) has these five numbers in the box. The region is the matter of other files.

| file | files | content |
|---|---|---|
| `M` = `T4.._m<n>` | 11,159 | a box R, a top tree T0 that cuts it into parts, a tree of cuts for each part (TR), the boxes of the parts in one long whole number (BN), and the kernel's answers: `boxesEqB EL BN n` (these are the boxes into which T0 cuts R) and `okAt k = true` for each part |
| `T4..G` | 455 | for up to some hundred M: from their checks the statement about each R, and from these the statement about a larger box that a small tree cuts into them (`uroot`) |
| `T4..Pil` | 1,536 | the same for the box of one cell (`pilot_..`), out of files M or out of files `..G` |
| `T4QGrc<n>` | 127 | for up to 32 boxes with Q/P in the place of P/t: no point outside the region with \|Q/P\| <= 8/5 has s, t, psi and Q/P in the box (`KillOKPol UinfAt ..`), out of the cells above and a small tree. These, and 79 of the files `..Pil`, stand in the tables as they are |

A tree is a row of digits: a node halves the box across one of the five parameters, or it settles some of the eight labels (the signs of three square roots that occur in the equations): for
each of them it names a test, and the kernel evaluates that test with enclosures in whole numbers. A mark at a leaf stands for another reason, for example that the box lies in the region.

## The program

`program/node_texts.py` follows the top tree and halves the boxes on the way down, so all boxes of the parts come from R; it packs the numbers and puts the texts together. Their running text
stands in `data/forms.xz` with `{{..}}` where something is filled in. There are no floating point numbers and nothing is searched, so every machine writes the same text.

What is not here is the search for the trees: a program that halved a box and tried the tests until one worked for each label. Nothing depends on it, Lean checks every tree.

| file | content |
|---|---|
| `make.sh` | `bash make.sh MODULE OUT` writes one text to `OUT/MODULE.lean`; `@LIST` or `all` in the place of `MODULE` with a number of lanes writes many; `bash make.sh check OUT 8` writes every text, keeps only its SHA-256 and compares it |
| `data/certificates-NNN.xz` | a line for each M: name; running text; box; digits of the top tree; digits of the trees of the parts |
| `data/joined.xz` | a line for each file `..G` and `..Pil`: name; three running texts; the M, each with the number of its checks; the larger box; digits of the small tree |
| `data/forms.xz` | the running texts, a list for each kind |
| `data/single_texts.xz` | the 206 files that stand in the table as they are |
| `data/index.tsv` | first and last name of every table of certificates |
| `data/new_sums.tsv.xz` | module, SHA-256 of the published text, SHA-256 of the text as this folder writes it |

The digits: 0 to 4 halve the box across this parameter, then come the lower and the upper half; 5, a number and as many digits, or 9, a number in two digits and as many digits: a mask, its set
bits are the labels that are settled here, the bits above the lowest eight name the tests; 6: nothing is left to show; 7, a number and as many digits: a mark; 8: a part with a tree of its own.

Needed: `python3` (3.8 or newer), nothing beside its own library.

## Tested

Result of `check`: 13,277 texts, every sum right. Behind the comment at its beginning every text is the published one, letter by letter. A draw of 104 texts was written in a bare Debian 13
(python 3.13.5, nothing else), all with the right sum.

## Size and time

One text takes about a second; all of them together took less than a minute of processor time.

## Compiling the texts

Lean 4.35.0. A file reads nothing but its imported modules and starts no program; the option `Elab.async false` stands in the texts. Whether every file was compiled with one thread was not
collected.
