# Repaired pieces of the covering near two light bodies, labels minus minus (slots N1 and N2)

36,048 Lean files, that is 2,253 pieces with 16 files each: `NPAMC1.WR`, `WR2`, `WS`, `WS2` and `WT` with their short files `NPAMC1L.WR_..` and so on. Over these places the first piece had failed, and the piece was made anew: over a smaller or a moved box, or with a tube of another radius. The program is the one of the folder `cells-minus-minus-n`, which writes the other pieces; here it has a table of its own.

## What a file says

`NPAMC1.<group>.<zone>.<box>N1|N2.Piece` defines one chart piece, `piece : RGK1.D3G.PieceC (LeadCoreS 1)`: a box in the letters w, q, t (three pairs of numbers a/b in `data/pieces.tsv`), a region for the pair of unknowns (u2, u3), and the proof that no point of the chart over this box has its pair in this region.

The proof stands on 120 records, for the roots of the row system in five classes (12 PNa, 36 PNb, 18 PNeP, 18 PNeM, 36 PNf). A record is a tube with a cubic centre; its checks (`HKD.PTC.RecOK4C`) say that the rows contract on it, that three expressions have no zero there, and that one of eight test expressions (nine in route q) is positive on it. All checks are inequalities between whole numbers.

- `UD`: the tube of the one unknown that all records share, and that there is only one root in it.
- `NPAMC1L.<piece>K`: the rows and tests of the five classes in a short language (`KT4L.Key`). `NPAMC1L.<piece>R0` to `R5`: the 120 records as packed whole numbers, twenty a file, each checked by `KT4X.cB`.
- `E`: the rows and tests of the short language are those of the long one. `B0` to `B5` take the facts on the records from `R0` to `R5`.
- `Piece`: the rectangles round the tubes are pairwise apart and 120 in number; with that `piece` follows.

## The program

`bash make.sh MODULE OUT` finds the piece of MODULE in `data/pieces.tsv` and writes all its files below OUT. Many calls may run side by side into one OUT. The steps are those of `cells-minus-minus-n`, and its page describes them: the 120 roots of a fixed point are followed to the middle of the box, for each root a cubic centre, a radius and a test are found, and the records are written as Lean texts and then in their short form.

What is added here are two later editions of route q, the route near D = 1 with one class blown up. Column 10 of the table names the route of each piece:

- `a`: the plain route (1,535 pieces).
- `r`: route q with the second edition of its shared modules (`NPAMC1.PieceQBV3` and `PieceQBV4`; 709 pieces).
- `s`: route q with the third edition (`NPAMC1.PieceQBV5a` and `PieceQBV5`), which also holds across the line D = 1 (9 pieces).

## Data

`data/pieces.tsv` has one line for each piece: its module, its short name, the box (w, q, t), the slot, the route, the start files in the order in which they are tried, the radius of the common disc, the order of the sums (letter `a` or `h`, see the page of `cells-minus-minus-n`), and the last form (`L6` everywhere). `data/fit.txt` holds for every line of `pieces.tsv` the differences of a least-squares step, 42 whole numbers. The other files are the same as there, and `BLOW_PNa_v4.json` is added: the first class in blown-up letters for route `s`.

The program needs Python 3 with its standard library and a C compiler (`cc`, or the one named in `CC`). A piece takes about 50 processor seconds.

## What was checked

All 2,253 pieces were written with this folder, each by one call of `make.sh` in an empty environment, and every text was held against the texts of the proof: all 36,048 files have the right sum (Python 3.13.5 of Debian 13, AMD processors).

Eleven pieces of these groups are not here: the nine pieces `WST`, `WR.Q2.W1901Q170T41N2` and `WR.B.W945Q85T51q0N2`. For them this program finds no record of one class. They are written by the folder `repaired-cells-wall-cells-and-lower-far-roots`, like the pieces `NPAMC1.WB`, `BU` and `A2U` and the files `NPAMC1P` and `NPAMC1W`.

## Lean

Lean reads nothing but the texts, and `make.sh` reads nothing from outside of this folder. Options: `-DElab.async=false -Dweak.linter.all=false`. Seconds a file: 5 to 40.
