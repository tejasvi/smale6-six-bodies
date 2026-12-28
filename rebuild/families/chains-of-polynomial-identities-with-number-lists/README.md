# Systems of polynomial equations without a zero: chains of identities over long lists of numbers

These are texts, not a program: 238 files of the family `SmC143`. The main proof uses them beside its 39 inputs, in the case of joined clusters, and in part in input 20.

## What the files say

Each of the chains shows that a system of a few polynomial equations with rational coefficients has no complex zero at which certain other polynomials (the saturation factors) differ from zero. A chain begins with the given polynomials (`Facts`). Each step (`L00_..`, `L01_..`, ..) is an identity `T_1 f_1 + .. + T_k f_k = c g` with a whole number `c` that is not zero: where all `f_i` vanish, `g` vanishes too. The last steps give two polynomials in one unknown without a common root, and `Final` draws the conclusion (`core_false`). The files `K.*` do the same in one step: a combination of the given polynomials is a constant that is not zero.

The kernel checks an identity by putting numbers for the unknowns, powers of one large base (`SmC143.Kron` and the files beside it prove that this is enough), and comparing two whole numbers.

## THE NUMBERS LIE IN SEPARATE FILES, AND LEAN READS THEM WHILE IT COMPILES

The coefficients of 98 files stand in binary files, 3,271 in all. A line

```
bin_list P_Chom "number-lists/SmC143.SXm/L00_Chom__P_Chom.bin"
```

makes a definition out of such a file (`bin_list`, `bin_runs`, `bin_int`; the commands and the form of the files are explained in the text of `SmC143.BinData`). The kernel checks every such definition like any other; a wrong number could only make a later test fail.

The path is a relative one: **unpack `number-lists.tar.zst` in the folder at which Lean is started** (`zstd -dc --long=27 number-lists.tar.zst | tar -xf -`), beside the first folders of the module names. The pack is a file of its own beside the packs of the texts; `DATA.tsv` gives its size and SHA-256.

## Changed lines

In the texts as they were compiled the path was another one, and some comments named the places of source files. In the 98 files the path is changed and nothing else in the code; in 46 files a comment was made neutral, with the same number of lines. `changed_texts.tsv` gives for each of the 238 modules the SHA-256 of the text in the published list, that of the text in the pack, and what is changed. The path does not enter the compiled file: four files were compiled with two different paths, the compiled files were the same byte for byte. Where a changed comment is one that Lean stores (`/-! .. -/`), the compiled file differs in this comment only.

## Kinds of files

* 176 files `SmC143.SXm.., .S3m.., .SXk0.., .X4.., .S10..`: one step of a chain of identities between polynomials with whole-number coefficients: where the given polynomials and the earlier ones of the chain vanish, this one vanishes too (the kernel checks the identity in numbers to one large base); Facts holds the given system and the factors that may not vanish, Final the conclusion that the system has no such zero (core_false, x4_core_false).
* 43 files `SmC143.K..`: a certificate in one step that some polynomials have no common zero: a combination of them with polynomial coefficients is a constant that is not zero.
* 19 files `SmC143.BinData, SmC143.Kron.., and others`: written by hand: the check of an identity between polynomials by one comparison of whole numbers, the commands that read number lists (BinData), and the joins to the main proof (SX4..).

## The texts

238 names stand in `texts.list`, one a line, sorted. Every text was held against the published list of SHA-256 sums of the Lean texts before its path was changed; `changed_texts.tsv` gives the sum of the text as it stands in the pack.
Together 0.21 GB plain and 0.075 GB packed; the number lists 1.28 GB plain and 0.32 GB packed.

The pack of the texts also holds the 99 texts of the family `C116gX`, and the pack of the number lists their 4,099 lists. They do not count here: the folder `exact-products-with-number-tables` prints these 99 texts together with their tables.

## Compiling

What Lean reads while it compiles such a file: the files that it imports, and the number lists named in it (see above). No other program is started. Lean 4.35.0, Mathlib at commit 56a005855ea1.

Short names in the heads of the files are names of the first makers and their programs. They have no other meaning.
