# Certified cells from their start states, input 33

This folder writes 48,603 Lean files: the modules `T9PH2.CB.<chart>C.<zero>P<number>` and `T9PH2.C01C2C.<zero>P<number>` whose search still had its start values. They are used in input 33, below the theorem `D3ASM1.LastThmR23`. The other cells of the same kind (58,737 files, start values lost) have a folder of their own, `certified-cells-from-box-and-differences`; the files that join cells to pieces are written by `pieces-of-cells-contacts-and-kills`.

## What the files say

Near the edge of the space of masses the equations of the relative equilibria are written in charts: a system of N = 9 to 12 polynomial equations in N complex unknowns that depend on three real parameters. A cell is a small box of these parameters with one certified solution over the whole box. A file holds up to 16 cells (735,708 in all). For every cell it contains

- the data: a centre (N polynomials in the parameters, `cenSt`), an approximate inverse of the matrix of derivatives (N x N polynomials, `ySt`), the box (`pcs`) and radii `radN`, `rinN`, all as whole numbers at 2^-64;
- `check_row_rin`: the test of a contraction in whole-number arithmetic, evaluated by the kernel;
- `tube`: for all values of the parameters in the box there is exactly one vector y whose real and imaginary parts lie within `radN` of the centre and that solves the equations, and it lies strictly inside;
- `loc`: every solution within `radN` lies within `rinN`;
- `piece : PieceF T M`, the same in the words of the masses. M is the closed set of masses whose chart parameters lie in the box of the cell, T the set of all pairs (mass, u) with the mass in M and the chart point of (mass, u) in the tube. `PieceF T M` says: T is closed, lies over M and contains a neighbourhood (over M) of each of its solutions; over every mass of M it holds only finitely many solutions u of the ten equations `Z10`, and they stay bounded near every mass of M.

## How to call it

```
bash make.sh T9PH2.CB.BL4PZeC.O0461PZeP0 OUT     # one file, about one second
bash make.sh all OUT                             # all files; as many processes as the machine has processors, about 1.2 seconds of one processor a file
python3 program/make_cells.py check              # makes all texts and compares their SHA-256 with data/new_sums.tsv.xz
```

It needs Python 3 with numpy (any version) and a C compiler `cc`. Nothing is read outside this folder.

## What the program does

For every cell `data/` holds the box, the start state (N complex numbers, every digit of them) and a few settings, some 170 bytes. `program/cells_kernel.py` finds the solution at the centre of the box with Newton's method, walks from there to (DC + 3)^3 Chebyshev nodes, fits polynomials of degree DC (6 or 8) for the solution and DY (3 to 5) for the inverse matrix, rounds them to multiples of 2^-64, computes the bounds of the contraction test in exact whole-number arithmetic (`row_test.c`) and chooses the radii so that the test holds. `program/cells_text.py` puts the numbers into the text.

In 92,682 cells the radii themselves stand in the data: many of them were enlarged after the search until neighbouring cells met, and we know no rule that gives them again.

## Where the numbers come from

They were searched, not derived. A region of the three parameters was cut into boxes: a box for which the test failed was halved along the axis whose halves were closest to passing, and the solution at the centre of a half was followed from the centre of its box. The start states are these followed solutions. Nothing about the search enters the proof: Lean checks every test again, and a wrong number would be refused. The search programs are not needed to write the texts and are not part of this folder.

## Same bytes on every processor, and a neutral head line

The last digits of the fits depended on the processor on which a file was first written (six forms, called a, b, c, d, A, C here). Everything that differs between processors or versions of numpy is therefore written out in a fixed order: the constant matrices of the fits are tables (`data/fits.txt.xz`), and long products, Newton's method, inverses and linear systems are done by `numbers.c` step by step. All files were made twice, on a processor of Intel and on one of AMD, with the same bytes. The order of these steps is that of OpenBLAS 0.3.34 and of numpy 2.5.3 (both BSD-3-Clause); no line of their code stands here. The steps need a fused multiply-add, which processors have since about 2013; on an older one the C library imitates it, and one file of each of the six forms, tried in that way, came out the same.

All 48,603 files were written with this program from this data. Every file has one plain comment line that named the program that wrote it first; this line is neutral here, with the same number of lines. With the old words in place every one of the 48,603 texts has the published SHA-256 of the Lean text. `data/new_sums.tsv.xz` gives for every module the published sum and the sum of the text as it is written here. Lean does not keep plain comments, so the compiled files are the same.

The heads of the files, which Lean keeps, name the programs that wrote them first and their makers (`emit_lean1_v2.py`, `cb_prep_v1.py` and similar). These short names have no other meaning.

## Compiling

Lean 4.35.0, Mathlib at commit 56a005855ea1, one thread, option `-DElab.async=false`. In the map a question mark stands behind the option for the packages `T9PH2.CB.T13..`: part of them was compiled with two threads and without this option. None of these files was compiled again for this folder; only the texts were compared. No file reads or starts anything while it compiles; the imports are all it needs.

## What does not repeat to the byte

Nothing known.
