# Leaves of old roots over which a mass ratio is not real, as texts

4,645 modules of input 3 (names that begin with `C143M5.`) whose Lean texts go out as they are, in place of a program.
`texts.list` has all names, one a line, sorted. The modules of the same package that other packages build on were written by hand and
stand in the library.

## What such a file says

A chart describes configurations near a double collision, a root of the chart is one branch of solutions, and a cover cuts the place of
the root into leaves. The leaf files (`LL`, `LR`, `LG`, `LP`, `LS`, `LT`, `FL`, `FM`) state for a leaf that every solution whose root lies in
it has a quotient of two masses that is not a real number, or that this quotient has one fixed sign, or what holds where it is real on
the face tau = 1 of the chart. The root files (`RL`, `RG`, `RP`, `RF`, `RW`, `RK`) put the leaves of one root together: the set of solutions over the root,
its mirror image, or both are closed, so no positive masses belong to them.
The proof is a computation in Lean's kernel (`decide +kernel`) on the integers that stand in the file, with linear relations between
the masses that are proved in the library modules of the package.

## Why texts and not a program

About ten small programs printed them, one for each kind. They read the records of
the searches of several days, which are larger than the texts. The texts hold every number that Lean checks.

## Size

Packed side by side (sorted by name, zstd with a long window) the 4,645 texts take 136 MB, 29 KB a file; plain they are 554 MB, 119 KB a file.

## Versions and options

Lean 4.35.0 with the Mathlib of this release. Options of the command line: `--threads=1 -DElab.async=false -Dformat.width=1000`. Lean
reads nothing but the imported files while it compiles such a file, and starts no program.

## Heads

The stored heads (`/-! .. -/`) name the writer, its maker and the day; they stay as they are, so every text has the sum of the list of
sources.
