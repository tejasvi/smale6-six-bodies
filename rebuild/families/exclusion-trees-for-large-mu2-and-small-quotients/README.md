# Exclusion trees for large mu2 and for small quotients

A program with its tables. It writes 113,665 Lean files, all of them below the closing files of input 1: 7.8 GB of texts out of 62 MB.
**Neutral head**: the comments at the beginning of a text (one, in some files `NSK6BSQ34J<n>` two) named programs and folders of ours; here one comment says in the same number of lines
what the file is. A plain comment is not stored in the compiled file. `data/new_sums.tsv.xz` has for every module the SHA-256 of the published text and that of the text as this folder writes it.

## What the files say

A point (`NSDFormPoint`) is a solution of the equations of this part of the proof; mu2, u, P and Q are four of its numbers, the first one real, the others complex. A box is a row of
ten whole numbers, two ends (in units of 2^-40) for each of five real numbers. Every `rootsOK` says for some boxes: no point outside a certain region, with the conditions of the last
column, has its five numbers in the box. The region itself is the matter of other files.

| names | files | the five numbers | the boxes | region, conditions |
|---|---|---|---|---|
| `NSK6BSQ34J<n>..` | 90,911 | mu2, the two parts of u, the two parts of P | number 16 n to 16 n + 15 of the list `bandSRootBox` (350,336 boxes, mu2 from 64 to about 244) | `FarSHand7`; \|u\| <= 1, \|P\| <= 1 |
| `NSG48<x>C<a><b>K<k>..B<n>..` | 22,754 | mu2, the two parts of u (a = 0) or of 1/u (a = 1), the two parts of Q/P | from number n N on in the list `recvRootBoxS .. a k` (mu2 from 2^k to 2^(k+1), k at most 5; N = 8, 16 or 128) | `RegR` or `RegRW3`; mu2 <= 64, \|Q/P\| <= 1/2, \|u\| or \|1/u\| <= 1, \|1/P\| (b = 0) or \|P\| (b = 1) <= 1 |

A letter behind the number n (X, T, H, N, K, Y, L) marks a module that has only some of the N boxes; its theorem names those that are left out, and another module has them. Together the
modules have every one of the 350,336 boxes of the first list and of the 225,792 of the second exactly once.

The proof for a box is a tree of cuts. A node halves the box across one of the five parameters, or it settles some of the eight labels (the signs of three square roots that occur in the equations):
for each of them it names a test, and the kernel evaluates that test with enclosures in whole numbers. A mark at a leaf stands for another reason, for example that the box lies in the
region. If all tests of the tree have the wanted answer, the statement holds for the whole box. A tree is cut into portions of a few leaves (8 to 64), and one file holds the trees of
up to 128 boxes:

| file | content |
|---|---|
| `X` | the trees in some long whole numbers: the digits of the portions, their boxes, the place of the first digit of each portion, the open labels, the portions below each portion, where that list begins, and the first portion of each tree; in most files `NSG48..` six such numbers for each group of 512 portions. Then the functions that read them, and kernel checks: `kcheck ch_j : okRangeG okAt a n` for the portions a .. a + n - 1, `kcheck rr_j` for the first boxes |
| `XP0`, `XP1` .. | the checks `ch_j` where they are too many for one file |
| `XGlue` | from these checks to the statement about the boxes |

## The program

Everything follows from the trees. `program/cut_trees.py` cuts a tree into portions (from the leaves up, always the heavier half first), numbers them and halves the boxes on the way
down. `program/forest_texts.py` packs the numbers, deals the checks out to the files and puts the texts together; their running text stands in `data/forms` with `{{..}}` where something is
filled in. There are no floating point numbers and nothing is searched, so every machine writes the same text.

What is not here is the search for the trees: a program that halved a box and tried the tests until one worked for each label. Nothing depends on it, Lean checks every tree.

| file | content |
|---|---|
| `make.sh` | `bash make.sh MODULE OUT` writes one text to `OUT/MODULE.lean`; `@LIST` or `all` in the place of `MODULE` with a number of lanes writes many; `bash make.sh check OUT 8` writes every text, keeps only its SHA-256 and compares it |
| `data/trees-NNN.xz` | 576,128 trees of 26,719 files `X` in 30 tables. A table is one text: the number of files, then a line for each (name; style; number of files `XP..`; 1 with `XGlue`; numbers of the boxes in the list, where some are left out; the box of each tree; number of digits of each tree), then all digits in one row. The digits are explained at the head of `program/cut_trees.py` |
| `data/index.tsv` | first and last name of every table |
| `data/styles.tsv`, `data/forms/` | 118 styles: which running texts, how many leaves a portion and a check have at most, how the checks are dealt out |
| `data/new_sums.tsv.xz` | module, SHA-256 of the published text, SHA-256 of the text as this folder writes it |

Needed: `python3` (3.8 or newer), nothing beside its own library.

## Tested

Result of `check`: 113,665 texts, every sum right. Behind the comments at its beginning every text is the published one, letter by letter.
A draw of 123 texts was written in a bare Debian 13 (python 3.13.5, nothing else), all with the right sum.

## Size and time

One text takes about a second, the largest four seconds; all of them together took half an hour of processor time.

## Compiling the texts

Lean 4.35.0. A file reads nothing but its imported modules and starts no program; the option `Elab.async false` stands in the texts of `X` and `XP..`. Whether every file was compiled
with one thread was not collected.
