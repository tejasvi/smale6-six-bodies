# Walks over boxes of templates, record programs and output identities: as texts

52,481 modules (names that begin with `L6E11.` and `L6E14.`) whose Lean texts go out as they are, in place of a program.
`texts.list` has all names, one a line, sorted. `names/` has the same names in the seven lists of `MAP.tsv`.
1,560 modules with these beginnings stand in the common library; 51 of them are in this folder too.

They are needed in the part of the closing proof that belongs to none of the 39 inputs: `K2LRZ.ZD41RestV6`,
`L6E11.K41C11MatchRestV6V1` and `C116SDG.TTRDgG00V1` stand on them. A few are also needed by inputs 3, 6, 30, 31 and 35.

## What the files say

* **Walks over boxes** (`TTRZC..`, `TTRDZ..`; 25,098). A template is one straight-line program for one sign case, in three
  variables. A file has some hundred to some thousand boxes; the kernel tests each of them (`leafOK .. = true`), a tree of cuts glues them, and
  `concl_<n>` says for every solution (facts `E4KFacts`) whose point lies in the large box what the template proves: that there is
  none, or `2 <= s25 * p25`, or that `u2 ^ 3` lies outside a small interval, or that a 6 x 6 matrix has no kernel but 0 or a
  product of three numbers is not 0. Which of these it is, or which of them one after the other with "or", stands in the statement.
* **Programs of the templates** (`TTRDP`, `TTRDX`, `TTRXQ`, `TTRDA`, `TTRAC`, `TTRDS`, `TTRDM`, `TTRRR`, `TTRDW`; 13,156). The
  program and its table of tests, what each instruction computes, names for the expressions in between, what they are at a solution,
  and the step from a cover of a box to the end statement (`wrap`).
* **Record programs** (`CB2..`; 8,651). For the program of one record: the value of an instruction at a solution as a closed
  formula (`V 35 = p35 * a3 / a2`), an output (`out_<n>`), and at the end (`excl`): if the tests cover a box, no solution lies in it.
* **Output identities** (`KBC..`; 2,849). One output of a record's program is a stated product of known factors. Both sides are
  brought into a factored form; the kernel checks these forms instruction by instruction and the chain of steps between them.
* **Output identities with packed integers** (`GCC..`, `GBC..`; 1,836). The same for the largest outputs: polynomials are written
  as single integers, and the identity is cut into slabs.
* **Other files** (891): programs and tables of the records (`K41Rec..`, `K41FG..`), 126 leaves of two trees (`E916..`), and band,
  edge and corner pieces (`E7..`, `C142..`, `C146..`), some of them written by hand.

## Why texts and not programs

Some forty programs, many of them in several editions, wrote these files, out of records of a search. They were not run again. The texts fold up
well, so they take little room.

## Size

19.9 GB plain, .79 GB packed: one pack of all 52,481 texts, sorted by name (zstd, level 17, window of 128 MB, unpack with `--long=27`). By kind, plain:
walks over boxes 16.7 GB (666 KB a file), packed integers 1.2 GB, programs of the templates .9 GB, output identities .6 GB, record programs .3 GB,
other files .1 GB. The largest file has 21 MB. Every text was taken out of the saved sources and held against its SHA-256 in the list of the Lean
sources (52,481 of 52,481), and the finished pack was read back once more.

## Stored heads and comments

Nearly every file begins with a plain comment (`/- .. -/`) that names the program which wrote it, a day and a folder. Lean does not
keep plain comments, so they do not count for the compiled file. In 22,636 files words without a
meaning for a reader were taken out of these plain comments, line for line; their compiled files stay the same.

Heads `/-! .. -/` and comments `/-- .. -/` are stored in the compiled file. They are as they were (they name the program and the file of
boxes from which a walk was written) but for five files, `names/stored-heads-changed.txt.zst`: there one or two words are gone from a stored
comment, so the compiled file has another sum than ours, with the same statements and proofs.

## Compiling

Lean 4.35.0. A file reads no data file and starts no program.
