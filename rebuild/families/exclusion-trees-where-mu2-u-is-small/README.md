# Exclusion trees where mu2 u is small

A program with its tables. It writes 34,528 Lean files, all of them below the closing files of input 1: 1.3 GB of texts out of 6 MB.
**Neutral head**: the comment at the beginning of a text as it was compiled named programs and folders of ours; here a comment says in the same number of lines what the file is. A plain
comment is not stored in the compiled file. `data/new_sums.tsv.xz` has for every module the SHA-256 of the published text and that of the text as this folder writes it.

## What the files say

A point (`NSDFormPoint`) is a solution of the equations of this part of the proof; mu2, u, P and Q are four of its numbers, the first one real, the others complex. Here mu2 and u are
written with three real numbers: mu2 = s^-6 and mu2 u = t^3 e^(i psi) / 2 with s, t > 0 (`U0At`), and a complex number Y stands for the quotient Q/P. How it does so says a relation
between the point and Y, which also names a sheet and a side: `FibZm` in the files `ZM..`, `FibOm` in `OU0ON..`, `FibOU` or `FibOU8` in the other files `OU0O..`. A box is a row of ten
whole numbers, two ends (in units of 2^-40) for each of s, t, psi and the two parts of Y; in these files s goes from 1/2 to 1, that is mu2 from 1 to 64.

The statement about a box (`KillOKU0Zm`, `KillOKU0O`): no point outside a certain region has s, t, psi and a number Y in that relation in the box. The region (`RegZMp`, `RegZMm`,
`RegON`, `RegOE3S`, `RegOE8` and its sisters) is the matter of other files.

| file | files | content |
|---|---|---|
| `ZM.._<n>`, `ZM.._<n>_<k>`, `OU0O.._<n>` | 26,337 | `X`: one to fifteen trees of cuts in some long whole numbers: the digits of the portions, their boxes, the place of the first digit of each portion, the open labels, the portions below each portion, where that list begins, the first portion of each tree, and the box of each tree. Then the functions that read them, and kernel checks: `kcheck ch_j : okRangeG okAt a n` for the portions a .. a + n - 1, `kcheck rr_j` for the first boxes |
| `ZM..Glue` | 7,676 | from these checks to the statement about the box of every tree (`rootsOK`) |
| `OU0O.._MG<n>` | 483 | the same for up to forty `X` one after the other |
| `ZM..Top`, `OU0O..TopM` | 32 | the statement about one large box (`top_root`): a small tree cuts it into the boxes above. These stand in the tables as they are |

The proof for a box is a tree of cuts. A node halves the box across one of the five parameters, or it settles some of the eight labels (the signs of three square roots that occur in the
equations): for each of them it names a test, and the kernel evaluates that test with enclosures in whole numbers. A mark at a leaf stands for another reason, for example that the box
lies in the region. If all tests of the tree have the wanted answer, the statement holds for the whole box. A tree is cut into portions of at most sixteen leaves.

## The program

Everything follows from the trees. `program/cut_trees.py` cuts a tree into portions (from the leaves up, always the heavier half first), numbers them and halves the boxes on the way
down. `program/forest_texts.py` packs the numbers and puts the texts together; their running text stands in `data/forms` with `{{..}}` where something is filled in. There are no floating
point numbers and nothing is searched, so every machine writes the same text. (The folder exclusion-trees-for-large-mu2-and-small-quotients has the same program without the files `.._MG`.)

What is not here is the search for the trees: a program that halved a box and tried the tests until one worked for each label. Nothing depends on it, Lean checks every tree.

| file | content |
|---|---|
| `make.sh` | `bash make.sh MODULE OUT` writes one text to `OUT/MODULE.lean`; `@LIST` or `all` in the place of `MODULE` with a number of lanes writes many; `bash make.sh check OUT 8` writes every text, keeps only its SHA-256 and compares it |
| `data/trees-NNN.xz` | 75,238 trees of 26,337 files `X` in five tables. A table is one text: the number of files, then a line for each (name; style; 0; 1 with `XGlue`; -; the box of each tree; number of digits of each tree), then all digits in one row. The digits are explained at the head of `program/cut_trees.py` |
| `data/batches.xz` | the 483 files `.._MG<n>`: name; two running texts; line ends between two parts; the `X`, each with the number of portions of each of its checks |
| `data/single_texts.xz` | the 32 files `..Top`, `..TopM` |
| `data/index.tsv` | first and last name of every table of trees |
| `data/styles.tsv`, `data/forms/` | 28 styles: which running texts, how many leaves a portion and a check have at most |
| `data/new_sums.tsv.xz` | module, SHA-256 of the published text, SHA-256 of the text as this folder writes it |

Needed: `python3` (3.8 or newer), nothing beside its own library.

## Tested

Result of `check`: 34,528 texts, every sum right. Behind the comment at its beginning every text is the published one, letter by letter. A draw of 104 texts was written in a bare Debian 13
(python 3.13.5, nothing else), all with the right sum.

## Size and time

One text takes about a second; all of them together took four minutes of processor time.

## Compiling the texts

Lean 4.35.0. A file reads nothing but its imported modules and starts no program; the option `Elab.async false` stands in the texts of `X` and `..TopM`. Whether every file was compiled
with one thread was not collected.
