# Cells with one zero: the short halves, as texts

176,599 modules of input 33, all named in `texts.list`. They stand below the theorem `D3ASM1.LastThmR23`.

## What a file says

A cell is a small box in three parameters of a chart (a system of 11 or 12 polynomial equations in as many unknowns) together with one solution of these equations over the box. A file `<P>.<list>B<number>` holds up to ten cells. For each cell:

* `T` is the certificate: the box, centres of the solution as polynomials in the parameters, an approximate inverse of the linear part, radii. All of it as integers; the large numbers stand in the light file with the same list and number (for `BA2RC.<list>B0012` it is `BA2RL.<list>L0012`), which also holds the one long arithmetic check `ok`.
* `tube` and `loc` turn that check into statements: for all parameters of the box the equations have a solution inside the certified discs, and every solution in the outer discs lies in the inner ones.
* `c` and `h` are the middle and the half widths of the box, as integers over 2^64.
* `held` is what the files above use: for all masses of the box there is a solution in the certified region, two solutions there differ at most by one sign, and every solution there satisfies the inequality `TriHoldQ`.

## Why as texts

The long halves are written by the programs of three other folders: `cells-one-zero-light-halves` (`BA2RL`), `cells-one-zero-long-halves` and `cells-written-from-box-and-system` (`B40SVL`, `B40SYL`); 2,454 of them stand as texts in `cells-one-zero-long-halves-as-texts`. The short halves are small, so they go out as they are.

A short half compares numbers with its long half and fits only the published bytes of it (tried over the digits of a processor without AVX-512: 8 of 8 failed). So write the files of `cells-one-zero-long-halves` on a processor with AVX-512.

## Size

91 KB plain and 5.1 KB packed a file, measured on 89 files of one of the eleven families, packed one behind the other with zstd -19 --long=27. For all 176,599 files that is about .9 GB. The other families have the same form; they were not measured.

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false --tstack=1048576`. A file needs its light half first. It reads no data file and starts no program.

## Stored heads

The comments `/-! .. -/` at the head of a file and of every cell name the programs that wrote it. They are stored in the compiled file.
