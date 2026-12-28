# Links of the own-root records

22,699 Lean files of the family `N3BOwnL`, 6.0 GB of text (264 KB a file on average), out of a program of 9 KB and tables of 5.6 MB, byte for byte. They are used by the theorem `NPSOWN1.NPSClosedV1` (inputs 24 to 27) on one region of the parameters.

## What such a file says

A box is a range for three parameters (s, A, Tau). Two equations have four roots (u2, u3) there; over each root five more equations have 120 solutions (x, y, h12, h13, h23). The record of the whole box (`N3BRecs`) holds a tube around one root and tubes around the solutions. Where such a tube is too wide, there are records over parts of the box: some with the root tube of the box carried over (`N3BOwnMB`), some with a root tube of their own, the **own-root records** (`N3BOwnR`). These families come from other folders. A file `N3BOwnL` shows for the own-root records of one box that they fit together with the others.

For each own-root record there is one namespace, `k3_3_3_2__o6w` for instance: the part (3, 3, 2) of the box cut three times in half in each direction.

| name | content |
|---|---|
| `cn`, `hn`, `kk`, `sub_ok` | the part lies in the box, or in the part of another own-root record, its parent |
| `in_ok` | its root tube lies in the root tube of the parent |
| `self_sub`, `self_ok` | the record as a part of itself, in the form that later files want |
| `hL` | so its root is the root of the whole box, seen from the smaller part: `NPSOWN.OwnLink`, directly or by way of the parent |
| `wsN`, `caux_ok` | the tubes of the record are apart, also when the last three unknowns of one of them change their signs |
| `xrec`, `cross_rec` | they are apart from the tubes of the record of the whole box, in the same sense |
| `keepP`, `xreck`, `cross_rec_k` | the same against the part of that record that is still used (`keepP` says which solutions) |
| `x_..`, `cross_..` | the same against the other records whose parts it meets |

The lists hold one small number for each two tubes, which says why they are apart; the kernel computes the test with them.

## Use

    bash make.sh N3BOwnL.N3B_s17o128_r1_000.s17o128_r1_b42693 OUT

writes OUT/N3BOwnL/N3B_s17o128_r1_000/s17o128_r1_b42693.lean, in a tenth of a second. It needs Python 3.8 or later and nothing else. PYTHON=... names another than python3.

    python3 -B program/write_text.py OUT MODULE MODULE ...

writes several files.

## What is in the folder

- program/links.py: how a line of the tables becomes a file; its heading says what a line holds
- program/write_text.py: the main program
- data/: 33 tables, one for each slab and root. A line stands for a file: its records in their order, the parent of each, and the lists of small numbers
- samples/: two texts as make.sh writes them, one with a list `keepP`

The small numbers were found while the records were compared; they stand in the tables as they are. The map from a part to its parent (`cn`, `hn`, `kk`) is computed from the names.

## The name

`N3BOwnL.N3B_s23o128_r2_009.s23o128_r2_b44494` is slab 23/128, root 2, list 009, box 44494. A name with `.q` and a number at the end is a part of a file that was too long: a group of its records, with the same theorem names; the module without `.q` imports all its parts. A few names have `N3_` and slabs of 512, for boxes of an earlier list.

## How it was tested

The program has written all 22,699 files on December 27, 2026, with this folder as it is: every one has the published SHA-256.

## What Lean reads while it compiles such a file

Only the imported modules, among them the records `N3BRecs`, `N3BOwnR` and, in most files, `N3BOwnMB` of the same box. No data file. Our files were compiled with one thread and `-DElab.async=false`. On files of harder boxes one file took 12 minutes in the middle and up to 13 GiB of memory.

## The stored heads

The comment at the top of a file names the short name of a maker and the program that wrote it at the time. These lines stay as they are, so every text has the published SHA-256.
