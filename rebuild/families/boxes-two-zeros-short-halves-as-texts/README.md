# Boxes with two zeros: the short halves, as texts

All 105,412 modules `WHPF.*` of input 33, named in `texts.list`. They stand below the theorem `D3ASM1.LastThmR23`.

## What a file says

Close to a fold the equations of a chart have two solutions that come together, so one solution alone cannot be enclosed. A file `WHPF.W<box>` treats such a pair over one small box of three parameters: the unknowns of the chart are doubled (even and odd part of the pair, 22 unknowns), and the doubled system has one solution over the box.

* `T` is the certificate: the box, centres of the solution as polynomials in the parameters, an approximate inverse of the linear part, radii. The large numbers stand in the light file `WHPL.W<box>`, which also holds the one long arithmetic check `ok`.
* `tube` and `loc` turn that check into statements about the doubled system on the whole box.
* `held` is what the files above use: `HeldPFJ` for the pair (the solutions exist in the certified region and satisfy the inequality of the closing files).

`WHPF.ChartKit2V1` and `WHPF.ChartKit4V1` hold two facts about the charts that all boxes share.

## Why as texts

The program in the folder `boxes-two-zeros` writes both halves. The short halves are so small that they go out as they are.

The files `WHPF.*` compare numbers with the files `WHPL.*` and fit only their published bytes (tried over the digits of a processor without AVX-512: 3 of 3 failed). So write the files `WHPL.*` on a processor with AVX-512; without one take both halves from that program, on one machine.

## Size

11.5 KB plain and 1.1 KB packed a file, measured on 42 files, packed one behind the other with zstd -19 --long=27; about .12 GB for all.

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false --tstack=1048576`. A file needs its light half first. It reads no data file and starts no program.

## Stored heads

The comments `/-! .. -/` at the head of a file name the programs that wrote it. They are stored in the compiled file.
