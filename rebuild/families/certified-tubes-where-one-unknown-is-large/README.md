# Certified tubes where one unknown is large, and their links

A program with its tables: it writes the 55,320 Lean files whose module names have the form `E1CFND.<name>.<part>` (49,826) or `E1CFAM.<name>.<part>` (5,494), each byte for byte as it was compiled. (Six files with a single dot in the name, `E1CFND.SubXferE1V2` and others, were written by hand and stand in the common library.)

    bash make.sh E1CFND.T.NDW0020c000r003v0.Data OUT
    python3 program/write_text.py --all OUT 32            all files, 32 at a time

## What a file says

A kite of four bodies is described by two real parameters (x2, x3) and seven complex unknowns (W2, W3, v02, v12, v03, v13, v23), which are a zero of seven equations; its two free masses M2, M3 follow from them. A solution is *in scope* if 0 < x2 < x3, M2 > 0, M3 > 0 and M3 (x3 - x2) < 2 x2.

Where W2 is large the zeros are described in a chart (`CTK.E1V1`): W2 = 1/h^2, and the other unknowns are u, h a, h b, c, d, h e. The seven equations in h, u, a, b, c, d, e stay regular at h = 0. In the rotated chart h, a, b, e are replaced by i h, -i a, -i b, -i e, so W2 = -1/h^2.

A *tube* belongs to a box of (x2, x3) and to a rectangle of h whose real part is positive: it consists of all points over the box with h in the rectangle and u, a, b, c, d, e within six radii of six polynomials in x2 and h. There are 8,263 tubes, 4,661 in the first chart and 3,602 in the rotated one; the middle of the rectangle of h lies between 0.002 and 0.175 in absolute value, so W2 is some 30 to 250,000 in absolute value.

| files `E1CFND.T.<tube>`, `E1CFAM.T.<tube>` | number | content |
|---|---|---|
| `.Data` | 8,263 | the numbers: box, rectangle, polynomials `y0`, radii `rad`; for every small box of a grid over the rectangle and along its four sides a certificate: the zero as a polynomial of second order, with x3 as an unknown and h as given, an approximate inverse of the matrix of derivatives, two sets of radii. The kernel checks the grid (`chkG`) |
| `.C0`, `.C1`, .. | 37,688 | the tests of the small boxes in whole numbers (`interChunk`, `edgeChunk`), computed by the kernel |
| `.Asm` | 8,259 | `hyp`: every zero in the tube has h inside the open rectangle and lies strictly within the radii, and one of the sign tests of the chart on the masses holds for it. `pf80`: therefore the tube, in the first unknowns, is a *piece* over the box (`PieceFacts`): it is closed; its zeros over each point are bounded; it holds all points of the box near each of its zeros; and a solution in scope that lies in it, with the two conditions `CapHolds` and `Cap4th`, has real W2, W3 |

The other 1,110 files, all of them `E1CFND`, speak about a single point (x2, x3) that two boxes have in common:

| what | number | theorem |
|---|---|---|
| links | 904 | every zero in the one tube lies in the other tube (`x_..`) |
| links to columns | 142 | every zero in the tube lies in a column of small boxes of another family (`x_..`, `c_..`) |
| a zero | 32 | the tube holds a zero there (`e_..`) |
| apart | 16 | two tubes have no zero in common there (`d_..`) |
| columns to tubes | 16 | every zero in the column there lies in one of two tubes (`hc_..`) |

## What the program does

* `program/tube.py` computes the numbers of a tube from its box, its rectangle, the grid, the coefficients of the six polynomials `y0` and one zero near by: Newton steps along a path to the middle of the rectangle and from there to all points of a grid; polynomials of second order by least squares; inverses; all this in double precision, rounded to whole numbers over 2^80. The radii come from exact whole-number arithmetic, the same that Lean repeats. Nothing in it has to be trusted: Lean checks every certificate.
* `program/fixed_order.py` has the linear algebra for it, step by step: solutions, inverses, least squares.
* `program/write_text.py` finds the entry of a module and writes its text.
* `data/entries/`: 2,500 modules in a file, sorted by name; `data/entries.tsv` has the first name of each. An entry holds the text itself, or, for a `.Data` file, the short record of the tube, which `write_text.py` explains. `data/nine_points.json`: the factors of the one matrix of the least squares.

The boxes, rectangles and grids of the tubes, the coefficients of `y0` (a least squares fit to the zeros), the grouping of the tests and the search trees of the links were found by programs that are not in this folder; their results stand in the records and in the texts.

It needs Python alone and the command `zstd`: no numpy, no compiler, no special processor. (Python 3.13 or later; an older one has no `math.fma` and is much slower.)

## Why every processor gives the same bytes

In the first run the linear algebra came from a library (numpy with OpenBLAS) whose last digits depend on the processor. Two orders of adding up were at work, that of processors with AVX-512 (letter `a`, 8,197 tubes) and that of processors with AVX2 (letter `c`, 66 tubes). `fixed_order.py` has both, written out in single operations; the letter of the record chooses.

For 1,887 tubes (968 of `E1CFND`, all 919 of `E1CFAM`) the zero from which the first run started is lost. Their records start from a rounded one, taken out of our file, and also hold the differences between the numbers that the program finds from there and those of our file. The radii are computed for these tubes too.

## Checked

All 55,320 texts were written by this folder as it stands (`--all`, Python 3.13.5 on Debian 13, AMD processor with AVX-512) and compared with the list of the files that were compiled: 55,320 equal, none different. A draw of 88 files was written on an Intel processor as well: 88 equal. The command `zstd` has to be there.

## Time

A `.Data` file takes three to twenty seconds on one processor, a few with a fine grid some minutes, any other file a tenth of a second (opening its table); all files together some 25 processor hours.

## What Lean reads while it compiles such a file

Nothing but the imported modules. Options: `--threads=1 -DElab.async=false`.
