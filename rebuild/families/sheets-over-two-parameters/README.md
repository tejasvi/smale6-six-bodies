# Sheets over two parameters (158,329 files, `Diag2D_*`)

**What such a file says.** In a region of two parameters the zeros of a system of seven polynomial equations are followed. A *sheet* is one zero over a rectangle of
the region, cut into *tiles*. On each tile the zero is given as a polynomial of degree 3 with two radii; the kernel tests with whole numbers (`diagTileOk2D`) that there is
exactly one zero in the tube and, by the kind of the tile, that a sign excludes it or that it is one of the known collinear or symmetric solutions. The files of a sheet prove one after the
other that every tile passes (`b`, `T`, `B`), that the tiles fill the rectangle and fit together along all edges (`se`, `S`), and that the whole sheet
holds (`Agg`, `G`; small sheets in one file: `s`, `M`). `Band` lists all sheets of a band; the covers of the region use these lists. There are 569 bands and five systems
(`R`, `Cpm`, `Cmm`, `CppS`, `Cpp` in the name).

**How the text is made.** `bash make.sh MODULE OUT` writes `OUT/MODULE.lean`. Nearly the whole text is made of tiles, 455 whole numbers each: the box, the zero at
its middle, the polynomial, an approximate inverse of the Jacobian matrix of first order, radii, scales and the kind. They follow from the box and the zero.
`program/tile_numbers.py` computes them with whole numbers only (fixed point, 160 bits after the point) from the seven equations in `data/systems.json`; the tables keep the box, the
zero, the radii and scales, and for every other number how many units of its last place the number in the text lies away from the computed one. What is not a tile
(names, trees, theorems) stands in the table as it is. `program/sheet_text.py` puts both together, `program/tile_text.py` writes a tile.

**What repeats.** Every text comes out byte for byte on every machine: nothing is searched, no numerical library and no floating point number is used. All 158,329 texts were written from these tables and have the SHA-256 sums of the list.

**Two files to take from elsewhere.** For `Diag2D_HX1TA_CppS_sh10_Agg` and `Diag2D_HX1TA_CppS_sh11_Agg` the list has an older text without the line `set_option maxRecDepth 200000`, and so has this folder; Lean stops at that text
("maximum recursion depth"). The right texts stand among the library texts of the package, and `rebuild.py` takes them from there; their SHA-256 sums are
`07a9fed56ca5f83d7fbc3ed86e3f55c9859f8abd993e57bcb4db853a76c6ecd5` and
`e124f2fa23ad27969829d109c1676fcc4b3cdec82b2fc450823117ef7eac5fc5`.

**Where the numbers come from.** They were found once by a search in double precision: a zero followed by Newton steps from the edge of the region to the middle of a tile, its
Taylor polynomial, the inverse of the Jacobian matrix, then the largest radii that pass the exact test; tiles that fail are cut in two. The search is not part of this
folder: Lean tests every number anew, so it does not matter how it was found. `program/encode_sheets.py` is the way from texts to a table.

**Data.** `data/index.tsv`: number of the table, its first and last module, files, tiles. `data/tables/`: 763 tables, 835 MB together (5.3 KB a file; 1404297 tiles). An `.xz` file holds one line of JSON (names, system
and number of tiles of each file, and `odd`: the few numbers that are no multiple of a last place, kept as they are), one line of hexadecimal digits (448 bytes with the width of each
column in bytes, then the columns, lowest bytes of all columns first, one byte a tile; whole numbers x >= 0 stand as 2x, x < 0 as -2x - 1), then the texts with `@T@` in the place of
each tile, one behind the other with a line `@@@` between them.

**Time and versions.** The program reads nothing outside this folder. About 0.36 to 0.89 s for one file; `python3 -I -B program/sheet_text.py --table K OUT` writes all files of a table, 5 ms a tile. `bash make_many.sh NAMES OUT` writes all files named in the list NAMES (one name a line) on all processors. Python 3.8 or later, standard library
only; all texts were written with 3.14. Lean 4.35.0. The files read nothing but their imports and start no program. The options of their compilation were not collected; the texts
themselves switch `Elab.async` off.

2 of the files of this family come as texts, in the folder `single-files-as-texts`: this program writes an older copy of them that Lean does not accept (see "Two files to take from elsewhere" above).
