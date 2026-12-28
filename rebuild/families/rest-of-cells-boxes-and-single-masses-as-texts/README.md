# The rest of the cells, boxes and single masses, as texts

3,312 modules of input 33, all named in `texts.list`. They stand below the theorem `D3ASM1.LastThmR23`.

## What a file says

* `F5RC`, `MWRC`, `T9K3C`, `B40SV` (507 files): up to ten cells. A cell is a small box of three parameters together with one solution of a system of 11 polynomial equations over it. `tube` and `loc`: for every parameter of the box there is a solution in the certified discs, and every solution in the outer discs lies in the inner ones. `held`: for all masses of the box every solution there satisfies an inequality.
* `B3SL` (426 files): cells of the same kind for a system of 6 equations, with `tube` and `loc` only.
* `WHPL` (735 files): the long half of a box with two solutions that come close to each other: the certificate as integers and one test in integer arithmetic (`ok`). The short halves of these boxes stand among the texts of the folder `boxes-two-zeros-short-halves-as-texts`. Six of the names are not boxes but the equations of two charts, written as lists of arithmetic steps.
* `WHPB` (1,644 files; 385 more stand in the folder `single-masses-with-ten-discs-as-texts`): one point of the masses with ten discs around a solution. `mem_M`: the point lies in the region of a named set of solutions. `half` and `holds`: every solution in the ten discs belongs to that set after a turn or an exchange of the bodies.

## Why as texts

The programs for most files of these families stand in the folders `cells-one-zero` and `boxes-two-zeros`. For the files here a start value of the solution or the list of the cells is missing, or the program was not made fit for a stranger.

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false --tstack=1048576`. A file reads no data file and starts no program.
