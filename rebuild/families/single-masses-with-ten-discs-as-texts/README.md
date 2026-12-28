# Single masses with ten discs, as texts

385 modules of input 33, all named in `texts.list`. They stand below the theorem `D3ASM1.LastThmR23`.

## What a file says

One point of the masses with ten discs around a solution. `mem_M`: the point lies in the region of a named set of solutions. `half` and `holds`: every solution in the ten discs belongs to that set after a turn or an exchange of the bodies. 1,644 files of the same kind stand in the folder `rest-of-cells-boxes-and-single-masses-as-texts`.

## Why as texts

Each file joins a point found by another search to a set named by hand; the program that wrote them was not made fit for a stranger. The files are small, about 100 KB plain.

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false --tstack=1048576`. A file reads no data file and starts no program.
