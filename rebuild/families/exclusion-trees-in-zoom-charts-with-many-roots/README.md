# Exclusion trees in zoom charts with many roots

A program with its tables. It writes 24,327 Lean files, all of them below the closing files of input 1: 1.3 GB of texts out of 16 MB. The names stand in `names/`, one list for each line of `MAP.tsv`.
**Neutral head**: the comment at the beginning of a text as it was compiled named programs and folders of ours; here a comment says in the same number of lines what the file is (and in one
plain comment further down the name of a program is left out). A plain comment is not stored in the compiled file. `data/new_sums.tsv.xz` has for every module the SHA-256 of the published
text and that of the text as this folder writes it.

## What the files say

A point (`NSDFormPoint`) is a solution of the equations of this part of the proof; mu2, u, P and Q are four of its numbers, the first one real, the others complex. The files `GSC1Z..` belong
to 109 long lists of boxes, and all files of a list begin with the same name X. A box is a row of ten whole numbers, two ends (in units of 2^-40) for each of five numbers: mu2,
the two parts of u (`PlainAt`), and the two parts of a complex number Y that is computed from the point (`FibQZ`: the quotient of two small numbers, so it shows a small place enlarged).

The statement about a box (`RootOKZ Reg qc`, by way of `KillOKPl`): no point outside a certain region has these five numbers in the box. In the lists `GSC1Z..YFree..` (`RootOKG`) Y may be any
number. In the lists `GSC1Z..Rcov..` (`RootOKR`) the statement is another one: a point outside the region whose mu2 and u lie in the box has its Y in the box too. The region (`HandRegZ..`) is
the matter of other files.

| file | files | content |
|---|---|---|
| `X` | 85 | some 1,000 to 30,000 trees of cuts, one for each box, in eight long whole numbers: the digits of the portions, their boxes, the place of the first digit of each portion, the open labels, the portions below each portion, where that list begins, the first portion of each tree, and the box of each tree. Then the functions that read them |
| `XK<n>` | 22,208 | kernel checks: `kcheck ch_j : okRangeG okAt a n` for the portions a .. a + n - 1, `kcheck rr_j` for the first boxes. Check j stands in file j mod (number of files) |
| `XGlue` | 85 | from all checks to the statement about every box (`rootsOK_X`) |
| `XFinal` | 91 | the same under the names that other files use |
| `XEqP<n>`, `XEq` | 1,858 | the boxes are those of a table of another file: `rootBox i = zroot.. i` |

For 37 of the 109 lists all these files are here, for 48 all but the checks `XK..`, and for the other 24 all but `X` and `XGlue`; what is missing stands in other folders.

The proof for a box is a tree of cuts. A node halves the box across one of the five parameters, or it settles some of the eight labels (the signs of three square roots that occur in the
equations): for each of them it names a test, and the kernel evaluates that test with enclosures in whole numbers. A mark at a leaf stands for another reason, for example that the box
lies in the region. If all tests of the tree have the wanted answer, the statement holds for the whole box. A tree is cut into portions of at most sixteen leaves.

## The program

Everything follows from the trees. `program/cut_trees.py` cuts a tree into portions (from the leaves up, always the heavier half first), numbers them and halves the boxes on the way
down. `program/zoom_texts.py` packs the numbers, puts the portions into checks (at most sixteen leaves each), deals these out to the files and puts the texts together; their running text
stands in `data/forms.xz` with `{{..}}` where something is filled in. There are no floating point numbers and nothing is searched, so every machine writes the same text.

What is not here is the search for the trees: a program that halved a box and tried the tests until one worked for each label. Nothing depends on it, Lean checks every tree.

| file | content |
|---|---|
| `make.sh` | `bash make.sh MODULE OUT` writes one text to `OUT/MODULE.lean`; `@LIST` or `all` in the place of `MODULE` with a number of lanes writes many; `bash make.sh check OUT 8` writes every text, keeps only its SHA-256 and compares it |
| `data/checks.xz` | a line for each X: name; the running texts of its six kinds of files (0: not here); number of boxes; number of files `XK..`; the table of the other file; leaves a portion at most; leaves a check at most; the number of portions of each check |
| `data/trees-NNN.xz` | the 1,486,569 trees of the 85 files `X` in 20 tables. A table is one text: the number of files, then a line for each (name; the box of each tree; number of digits of each tree), then all digits in one row. The digits are explained at the head of `program/cut_trees.py` |
| `data/forms.xz` | the running texts, a list for each kind of file |
| `data/single_texts.xz` | two files `XEq` that stand in the table as they are |
| `data/index.tsv` | first and last name of every table of trees |
| `data/new_sums.tsv.xz` | module, SHA-256 of the published text, SHA-256 of the text as this folder writes it |

Needed: `python3` (3.8 or newer), nothing beside its own library.

## Tested

Result of `check`: 24,327 texts, every sum right. But for these comments every text is the published one, letter by letter. A draw of 102 texts was written in a bare Debian 13 (python 3.13.5,
nothing else), all with the right sum.

## Size and time

A file `X` takes a few seconds, every other one about a second; all of them together took four minutes of processor time.

## Compiling the texts

Lean 4.35.0. A file reads nothing but its imported modules and starts no program; the option `Elab.async false` stands in the texts of `X` and `XK..`. Whether every file was compiled with
one thread was not collected.
