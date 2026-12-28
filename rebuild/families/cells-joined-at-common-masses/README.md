# Cells joined at common masses

This folder gives back the Lean texts of 76,128 modules in 16 packages (the lines of `MAP.tsv`). They belong to one part of the proof, input 33.

**What such a file says.** A certified cell is a small box of masses with a tube around one solution: over every mass of the box the tube holds exactly one solution of the ten equations and its copy with the other sign. At both of them a criterion holds that other files use to exclude them: `KillZK` asks for `MWBFK.TriHK` in both orders of bodies 2 and 3, `KillG` for `TriHK`, or for `T1P` in one of the two orders. Such cells are joined into larger pieces (`PieceKK`, `PieceP`). The boxes in which two pieces have masses in common are ordered into chains, each with a connected set of common masses. When for every chain one mass is named over which a solution belongs to both pieces, then both hold the same solutions over all their common masses, and together they are one piece again. Every join is one theorem `n<number>`; the last file of a piece states it whole (`piece`). Of the files 73,447 are of this kind. The other 2,681 say how the pieces are used: which masses they cover, which cells and windows lie in them.

**How a text is made.** The tables `data/<package>.zst` hold the texts without the two long lists that stand in every line with `MWGL.incl_of_L`; in their place stands `@ @`. The lists follow from the numbers in front of them in the same line. Such a line says that a point with the scaled coordinates a1/d, a2/d, a3/d, each with its sign (1 = negative), lies in a cell. Its list has one entry for every monomial (i, j, k) of total degree at most D, ordered by total degree, then i falling, then j falling: the sign of the monomial (1 = negative) and the number d^(D-i-j-k) a1^i a2^j a3^k. `program/inclusion_lists.py` writes them again, 2,253,150 pairs of lists in all. 77 lines keep their lists as they are.

**Use.**

    bash make.sh MODULE OUT                                  one text, written to OUT/<its path>.lean
    python3 -I -B program/make_all.py OUT 8 [PACKAGE ..]     all texts, or those of some packages, with 8 processes
    python3 -I -B program/make_all.py - 8                    all texts are made and compared, nothing is written

Each text is held against its SHA-256 in `data/index.tsv.zst`. That file has one line a text: module, table, first byte and length of the block in the table, first byte and length of the text in the opened block, SHA-256 of the full text. A block holds up to 250 neighbours by name and is a zstd frame of its own.

**What it needs.** Python 3 and the command `zstd` (tested with 3.13 and 3.14; from 3.14 on Python's own module is enough). Only whole numbers are computed, so the texts come out the same on every machine. The program reads nothing from outside this folder (`INPUTS.tsv`: none). One text takes a quarter of a second; all of them, 7.8 GB, take 35 seconds with 8 processes.

**What Lean reads while it compiles such a file.** Only the imported modules, no data file and no program.

**What does not repeat to the byte.** 71 files have a neutral head (`data/new_sums.tsv`: module, SHA-256 of the published text, SHA-256 of the text as it is written here): one or two lines of the comment at the head, or of a comment before a theorem, are written in other words here; the number of lines and everything else is the same. Lean stores these comments, so the compiled files of these 71 modules differ from ours in the comment. All other texts are the same byte for byte.

**Where the tables come from.** Which cells are joined, in which order and at which mass was found by a search over the certified cells. Its result is what the tables hold. Nothing in the proof rests on the search: Lean checks every join.
