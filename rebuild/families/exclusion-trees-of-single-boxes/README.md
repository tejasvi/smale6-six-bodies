# Exclusion trees of single boxes

A program with its tables. It writes 89,977 Lean files, all of them below the closing files of input 1: 1.3 GB of texts out of 16 MB. The names stand in `names/`, one list for each line of `MAP.tsv`.
**Neutral head**: the comments at the beginning of a text (one, in the 423 files without checks two) named programs and folders of ours; here one comment says in the same number of lines
what the file is. A plain comment is not stored in the compiled file. `data/new_sums.tsv.xz` has for every module the SHA-256 of the published text and that of the text as this folder writes it.

## What the files say

A point (`NSDFormPoint`) is a solution of the equations of this part of the proof; mu2, u, P and Q are four of its numbers, the first one real, the others complex. A chart describes it by five
real numbers, and a box is a row of ten whole numbers, two ends (in units of 2^-40) for each of the five. Every statement says for one box: no point outside a certain region has its five
numbers in the box. The region is the matter of other files.

| names | files | the five numbers | statement |
|---|---|---|---|
| `CON3W..`, `P3M..`, `W0C3Z..` | 47,663 | s, t, psi with mu2 = s^-6 and 1 + mu2 u = t^6 e^(i psi) / 2 (`W0bAt`; in `P3MS..` t^3), and the two parts of a number Y that stands for Q/P (`FibO`, `FibZ`, `FibZZ2`; in `P3MS..` Y = P, `FibS1`) | `KillOKW0b` |
| `G25U..` | 31,895 | s with mu2 = s^-6, the two parts of 1/u, the two parts of Q/P; for points with \|P\| <= 1/5, \|1/u\| <= 1, \|Q/P\| <= 4/5 and mu2 from 1 to 64 (`G25Piece`) | `KillOKG25` |
| `PZS0..` | 7,204 | s with mu2 = s^-6, the two parts of w = 1 + mu2 u, the two parts of 1/P; for points of a domain with \|w\| <= W0 and \|1/P\| <= 1 | `KillOKGZ` |
| `CXCi..` | 3,215 | the blow-up coordinates of `XCAt` (mu2 = 1 + vs^6, 1/u = -(1 - vs^6 (rr e^(i phi) - 1))), the two parts of Q/P (`FibQH 0`) | `KillOKXW` |

The proof for a box is a tree of cuts. A node halves the box across one of the five parameters, or it settles some of the eight labels (the signs of three square roots that occur in the
equations): for each of them it names a test, and the kernel evaluates that test with enclosures in whole numbers. A mark at a leaf stands for another reason, for example that the box
lies in the region. If all tests of the tree have the wanted answer, the statement holds for the whole box. A tree is cut into portions of at most sixteen leaves:

| file | content |
|---|---|
| `X` | one tree (in `PZS0..` and `CXCi..` up to fourteen) in some long whole numbers: the digits of the portions, their boxes, the place of the first digit of each portion, the open labels, the portions below each portion, and where that list begins. Then the functions that read them, and kernel checks: `kcheck ch_j : okRangeG okAt a n` for the portions a .. a + n - 1. 423 files `CON3W.K<n>G<m>` have no checks: the trees `CON3W.RK<n>G<m>..` fill the same box and take their place |
| `XGlue` | from these checks to the statement about the box (`root_X`, `rootsOK_X`) |
| `G25U.AG<n>` | the same for up to fifty `X` one after the other |
| `..Top`, `..T<n>` | the statement about a larger box: a small tree cuts it into boxes above. These files stand in the tables as they are |

## The program

Everything follows from the trees. `program/cut_trees.py` cuts a tree into portions (from the leaves up, always the heavier half first), numbers them and halves the boxes on the way
down. `program/forest_texts.py` packs the numbers and puts the texts together; their running text stands in `data/forms` with `{{..}}` where something is filled in. There are no floating
point numbers and nothing is searched, so every machine writes the same text.

What is not here is the search for the trees: a program that halved a box and tried the tests until one worked for each label. Nothing depends on it, Lean checks every tree.

| file | content |
|---|---|
| `make.sh` | `bash make.sh MODULE OUT` writes one text to `OUT/MODULE.lean`; `@LIST` or `all` in the place of `MODULE` with a number of lanes writes many; `bash make.sh check OUT 8` writes every text, keeps only its SHA-256 and compares it |
| `data/trees-NNN.xz` | the trees of 60,617 files `X` in seven tables. A table is one text: the number of files, then a line for each (name; style; 0; 1 with `XGlue`; -; the box of each tree; number of digits of each tree), then all digits in one row. The digits are explained at the head of `program/cut_trees.py` |
| `data/batches.xz` | the 715 files `G25U.AG<n>`: name; two running texts; line ends between two parts; the `X`, each with the number of portions of each of its checks |
| `data/single_texts.xz` | the 1,066 files that stand in the table as they are |
| `data/index.tsv`, `data/others.tsv` | first and last name of every table of trees; the names that stand in the two tables above |
| `data/styles.tsv`, `data/forms/` | 27 styles: which running texts, how many leaves a portion and how many portions a check has at most |
| `data/new_sums.tsv.xz` | module, SHA-256 of the published text, SHA-256 of the text as this folder writes it |

Needed: `python3` (3.8 or newer), nothing beside its own library.

## Tested

Result of `check`: 89,977 texts, every sum right. Behind the comments at its beginning every text is the published one, letter by letter. A draw of 109 texts was written in a bare Debian 13
(python 3.13.5, nothing else), all with the right sum.

## Size and time

One text takes about a second; all of them together took four minutes of processor time.

## Compiling the texts

Lean 4.35.0. A file reads nothing but its imported modules and starts no program; the option `Elab.async false` stands in the texts of `X`, `..Top` and `..T<n>`. Whether every file was
compiled with one thread was not collected.
