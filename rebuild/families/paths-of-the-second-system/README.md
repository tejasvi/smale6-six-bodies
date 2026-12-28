# Paths of solutions of the second system

A program with three tables of start values (0.8 MB). It writes 14,807 Lean files: 13,230 of the package `RCC147` and 1,577 of the package `RCC147A`. The other files of the two packages, among them the pieces close to t = 0 (`E2pX`, `N2pX`), go out as texts.

    bash make.sh RCC147.Q2p_r99.Box0 OUT

writes all files of the leg `Q2p_r99`: `OUT/RCC147/Q2p_r99/Box0.lean`, `Box1.lean`, `Box2.lean`, `Window.lean`, `OUT/RCC147A/Q2p_r99/TubeData.lean`, `PathC.lean`, and the two files that all legs share, `RCC147.Prog.E2wPos` and `RCC147A.Slabs.XSE2`. One call a leg is enough; any name of the leg does it.

`make.sh` reads nothing outside of this folder (`INPUTS.tsv`: none).

## What a file says

`RCC147.Prog.E2wPos` holds a system of 12 complex equations in 12 complex unknowns with one real parameter t, written as 24 real equations and as a list of additions and multiplications. For every t between -31/64 and 63/64 the theorem needs 708 different solutions of it: 236 solutions and the two rotations of each. A leg follows one of the 236 over an interval of t:

* `E2p_r<i>` from t = 1/2 down to 1/64 (80 legs), `M2_r<i>` from 1/2 through 0 to -1/4 (156 legs), `O2p_r<i>` from 1/2 up to 63/64 (236 legs);
* `N2p_r<i>` from -1/4 up to -1/64 (80 legs), `Q2p_r<i>` from -1/4 down to -31/64 (236 legs).

The files of a leg:

* `Box<k>`: one interval of t with centre `c~` and half width `h`, as integers in units of 2^-128. `Pp`: the solution as a polynomial of degree 10 in t for the 24 real unknowns; `Yp`: an approximate inverse of the linear part, as a polynomial of degree 5; `r`, `K`: radii before and after one step. `box_ok`: the kernel checks one test in integer arithmetic. For every t in the box there is exactly one solution within `r` of the polynomial, and it lies within `K`.
* `Window`: the boxes of the leg joined: neighbours have the same solution at their common point, so there is a solution for every t of the leg.
* `TubeData`: for each of the 104 slabs of t a box around the solution, as numbers. `PathC`: `hull<k>` and `slab<k>` check that the solution lies in these boxes, `path_ok` says it for the whole leg.

The files `RCC147A.S0` to `S103` (texts) take the boxes of all legs on one slab and check that the 708 solutions are different.

## How the program works

* `program/make.py`: from the name to the leg, its start values and its interval, then the programs below.
* `program/lib/gen_ho_chain_v4*.py`: from the start values (45 digits, `data/start_half.txt` at t = 1/2, `data/start_minus_quarter.txt` at t = -1/4) box by box to the end of the leg. The four versions differ in the direction and in the rule for the width of the next box.
* `program/lib/emit_ho_nosat_v1.py`: the files `Box<k>` and `Window`; `program/lib/path_windows.py` with `tube_v1.py`: `TubeData` and `PathC`.
* `data/start_minus_quarter_turned.txt` and `data/turned.tsv`: a leg `M2` is made of two halves that meet at t = 0; the second half starts at t = -1/4 from the rotation of the solution that fits the first half.
* `data/slabs.txt`: the ends of the slabs, in units of 2^-128.

## Why the bytes come out

All numbers are computed with ball arithmetic of 256 bits and with whole numbers; the widths of the boxes depend on these numbers alone. No floating point library is involved, so the texts do not depend on the computer.

## Versions

Python 3 with python-flint 0.9.0 (FLINT 3.6.0); tried with Python 3.14. A leg takes 5 seconds to a minute and a half on one or two processors, all 788 legs some six hours of one processor.

All 14,807 files were written with this program, twice by two different hands: every one has the sum of our list. One leg was also made under Ubuntu 26.04: the same bytes.

The texts were made for Lean 4.35.0, Mathlib at commit 56a005855ea1.
