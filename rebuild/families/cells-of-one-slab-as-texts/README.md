# Cells of one slab: as texts

67,146 modules `B40SC.<list>B<number>` of input 33, all names in `texts.list`. Each holds a few cells: small boxes of the three
parameters, for each a certificate of one solution (polynomial centres, linear part, radii as integers) that Lean's kernel
checks (`by decide +kernel`), and the theorem `held`, that the conditions of the slab hold on the box. The numbers of a cell
stand in a second module, `B40SL.<list>L<number>`; the program in the folder `cells-one-zero-long-halves` writes 66,290 files of
`B40SL`, the others stand as texts in `cells-one-zero-long-halves-as-texts`.

A file here compares numbers with its file of `B40SL` and fits only the published bytes of it (short halves of this kind tried over the
digits of a processor without AVX-512: 8 of 8 failed). So write the folder `cells-one-zero-long-halves` on a processor with AVX-512.

They were printed by one program out of lists of cells that a search had found. The program and most of the lists exist; the
texts are small, so they go out as they are.

## Size

About 100 KB plain and 6.2 KB packed a file, together some .42 GB packed. Measured on 6,601 of the files (lists Z.., F.., G.., J..
and eight smaller kinds: 5 to 7 KB a file in each); the other kinds were not measured.

## Compiling

Lean 4.35.0. The options were not collected; `MAP.tsv` has the usual one with a question mark. The files read no data file.
