# Tiles around double roots, second ring

These are texts, not a program: 35,552 Lean files of 151 tiles, each with its SHA-256 in the list of the Lean sources. texts.list names them, MAP.tsv says what each kind of file states.

## What a tile is

Where two roots of the base equation meet, the tiles that follow one root do not work. A tile of this folder closes a disc in the plane of the first unknown around the double root: its middle moves linearly with the
masses, its radius is an integer over 2^30. A tile covers one box of the two masses (for instance -16+10 in the name `Xm16p10r0T374b`), one root (r0) and a range of the size parameter that begins at T = .374; the last
letters number the parts. The square around the disc is cut into cells (`n0`, `n1`, ..). Over each cell every class of solutions is enclosed in a tube or shown to be impossible there, and the tree of the squares
(`T`; in 106 of the tiles the files `S0`, `S1`, .. finish single squares before) puts the cells together to the statement: over the whole mass box and the range of T no solution with its first unknown in the disc is a configuration that the theorem has to exclude.

| file | what it holds |
|---|---|
| `G` | the slopes of the moving disc and its middle square, as integers |
| `n<k>_P` | the parameters of cell k: masses, square of the first unknown, packed polynomials, the tube of the base root |
| `n<k>_<i>`, `n<k>_x`, `b<i>` | tubes around some classes over a cell, with their closed integer tests |
| `S<i>` (in 106 tiles), `T` (in all) | `S<i>`: a finished square of the tree: nothing that the theorem has to exclude has its first unknown in this square and in the disc (`SqT`, `SqC`); `T`: the tree put together and the closing theorem `tile_closed`. The line of `MAP.tsv` for `S<i>` speaks of both |

## Where the numbers come from

They were searched: a program in floating point follows every known solution to the middle of a cell, fits a polynomial centre, rounds to integers and looks for radii with which the integer test passes; where it fails
the square is cut. A new search would give other numbers and prove the same statements, so the texts themselves are given here. The files MMA_p.., MMA_m.., MMA_V.. and MMA_W.. of the same kind come from a program with
tables in other folders; these 151 tiles are few enough to be given as they are.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1. Compiled with `-DElab.async=false`. Order: `G`, then `n<k>_P`, then `n<k>_<i>`, `n<k>_x` and `b<i>`, then `S<i>` or `T`.

## Size

One pack of 1.01 GB (zstd, in the order of the names).
