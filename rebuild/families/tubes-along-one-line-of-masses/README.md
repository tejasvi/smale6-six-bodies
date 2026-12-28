# Tubes along one line of masses

The files `RefA1C.Z10..`: 1,559 chains of interval Newton records, 323,463 records in all.

At the reference mass every zero of the ten equations (four body coordinates and six cubes of distances) is known. The masses then move along one line,
75, 300, 25344 (1 + 99 c), 25600 (1 + 99 c) with c from 0 to 111/11. A chain follows one zero along this line: the line is cut into slabs, and for every slab
one record says that the zero stays in a tube (centre, slope, radii) and is the only one there. Neighbouring records touch and nest, so the zero is followed from one end to the other.

| names | what it is |
| --- | --- |
| `Z10R<n>`, `Z10R<n>C<k>` | 1,312 chains in the parameter c, zero number n; C<k> = ten records, without C = the list of all records of the chain |
| `Z10T<code>`, `..C<k>` | the 122 constant chains of the trivial zeros |
| `Z10Kb<n>`, `Z10Qb<n>`, `Z10Sb<n>` with `C<k>` and `Sides` | 125 chains in the parameter s = 1/(1 + 99 c) in scaled coordinates, for zeros whose coordinates grow or shrink like powers of the mass; `Sides` = side conditions of the slabs |
| `Z10RowsV2`, `Z10CChRowsV1`, `Z10Far2RowsV1`, `Z10A2SRowsV1`, `LegRowsV1` | the equations as expressions, shared by all chains |

## The program

`bash make.sh MODULE OUT` writes the whole chain to which the module belongs. It needs python3 with numpy and a C compiler. It reads nothing from outside this folder (`INPUTS.tsv`: none).

* `data/starts.tsv`: one line a chain: name, coordinates, number of the zero, the zero at c = 0 as ten complex numbers in double precision, and its integers at 2^80 for the first record.
* `data/sums.tsv.xz`: the SHA-256 of every text. `make.sh` compares; if a chain comes out with other last digits, it says so and ends with code 3.
* `program/chain_search.py`: Newton's method and the tangent choose the centre and the slope in floating point, the radii come from an iteration in integers. The step along the line grows by 1.3 after a record and is halved after a refusal.
* `program/interval_kit.py`: the test itself in integers, in the same order as the checker in Lean. What passes here passes there.
* `program/linear.py`, `program/linear.c`: the approximate inverse and the solution of a linear system, every operation in a fixed order (that of OpenBLAS; notice in the head of the file).
* `program/charts.py`: the three scaled systems of coordinates. `program/lean_texts.py`: the text around the numbers.

## The last digits

The numbers in a record depend on the last digits of the approximate inverse in double precision, and a matrix library computes these in another order on every kind of processor.
`linear.c` writes out the order of the machine on which the texts were made, so the texts come out byte for byte whatever the processor; what numpy still does (products and sums of single numbers) is the same on every processor with AVX2, that is since about 2013.
Tested with Python 3.14.4 and numpy 2.5.3, on AMD processors with AVX-512 and in the settings of a processor without it.

All 1,559 chains were computed again with these starting values: 34,737 of 34,737 files are the same byte for byte.
One chain takes from a second to some five minutes on a free processor, about half of them 20 to 40 seconds.

## What Lean reads while it compiles such a file

Nothing but the imported modules. One file with ten records takes two to four minutes and 4 GB of memory.
