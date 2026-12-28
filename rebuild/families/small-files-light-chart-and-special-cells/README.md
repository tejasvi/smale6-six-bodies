# Small files of the light chart and of the special solutions

These are texts, not a program: 49,670 Lean files of five packages, each with its SHA-256 in the list of the Lean sources. `texts.list` names them. They stand below the closing file of input 3, `CoreTopFinalV41`.

| package | number | what the files say |
|---|---|---|
| `E1FLJ` (all files but the 107,405 tubes of the folder `tubes-light-chart`) | 13,016 | the cells of the light chart, one after the other: every certificate of a cell is excluded, and the last file of a cell gives theorem `leaf`, the statement `LeafKill` without an assumption: at every point of the cell a certain equation of degree four has a root in a given rectangle, and every point over the only root there is excluded |
| `CSLE` | 32,911 | the 32,710 files CSLE.C..: the kernel computes one test on the numbers of the file and it answers yes, so special pieces of one kind are excluded for one cell and one label; the other 201 belong to the same cells or are the library of these tests |
| `CSLEJ` | 2,079 | the exclusions of `CSLE` put together for a cell |
| `DQ1bHK` | 1,408 | the 84 ordinary solutions of a cell are excluded (theorem `hkillO`) |
| `E1FLKD` | 256 | the kernel computes one test on the numbers of the file and it answers yes: one certificate and one lift |

## The files of `E1FLJ`

`names/E1FLJ_rest.txt.zst` names the 13,016 files. The first letter tells the kind: `K` records of the certificates with their tubes (2,599), `H` parts of the exclusions (6,074), `F` all exclusions for some solutions (2,548), `G` the last file of a cell (807), `L` and `N` the same theorem under a second name (19), `W` and `E` the last files of nine cells that are put together from two charts (19), `T` tubes in two older forms (949), and two library files (`CutV2`, `EraV1`).

## Size

Together less than 1 GB, each file packed by itself with zstd -19: `E1FLJ` about 0.26 GB, `CSLE` at most 0.6 GB, `CSLEJ` 0.006 GB, `DQ1bHK` 0.005 GB, `E1FLKD` 0.055 GB. These are estimates from samples.

## Programs

All of them were written by programs. `E1FLJ`, `CSLEJ` and `DQ1bHK` are lists of names in a fixed form, `CSLE` and `E1FLKD` hold numbers that were found by a search. The texts are small, so they stand here in place of the programs.
