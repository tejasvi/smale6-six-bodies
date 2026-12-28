# Boxes away from the diagonal (1,595,458 files, `AM1F_*`)

**What such a file says.** Over a box in two parameters `x2`, `x3` all zeros of a system of seven polynomial equations are followed. Each zero is a *sheet* over the box, cut into
*tiles*. On each tile the zero is given as a polynomial of degree 3 with two radii; the kernel tests with whole numbers (`checkTileHybR3`) that there is exactly one zero in the
tube and, by the kind of the tile, one thing more: that the masses that belong to the zero are not real, not positive or not in the range looked at (kinds 0 and 5), that the zero is
the collinear one (kind 1) or the kite (kind 2), or that it is its own mirror image, so that its first two unknowns are real (kind 3). The files `S000`, `S001`, .. of a box hold its tiles with
their tests. `Tree` puts them together: every sheet is a tree of tiles that fill the box and fit together along all edges. In boxes with very many tiles the trees are
spread over more files: `TreeB` holds the four numbers of the box, `TreeP` whole trees of a part of the sheets, `TreeU` lower parts of the tree of one large sheet, and `TreeJ` puts these
together; `Tree` then joins all of them. There are 82,564 such boxes; five more files, `AM1F_cz.._cac_y0_Tree` and the like, hold only the four numbers of a part of a larger box and take over the
sheets of that box.

**How the text is made.** `bash make.sh MODULE OUT` writes `OUT/MODULE.lean`. Nearly the whole text is made of tiles, 455 whole numbers each: the small box, the zero at
its middle, the polynomial, an approximate inverse of the Jacobian matrix of first order, radii, scales and the kind. All others follow from the small box and the zero. The tables
in `data/` keep these two, the radii, the kind and the way in which the other numbers were computed:

* Way 1 (20,209,777 tiles) and way 2 (18,005 tiles): with double numbers, as numpy and the library OpenBLAS do it on a processor without AVX-512 and on one with it. `program/tile_doubles.py` and
  `program/small_inverse.py` write every single step out in plain Python, so that every machine gives the same last digits.
* Way 3 (5,158,511 tiles): with 60 digits, where double numbers were not good enough. `program/tile_exact.py` (with `program/tile_numbers.py`) computes them with whole numbers only (fixed point, 160 bits
  after the point) from the seven equations in `data/systems.json`; here the first digits of the zero are enough.
* Way 0 (182,182 tiles): the few tiles that none of these gives. The table keeps for every number how many units of its last place it lies away from the exact value.

A tile stands in the text in one of two written forms: as a record of its numbers in decimal digits or, for 6,579,264 tiles, as one hexadecimal number after `decodeTile` (the lowest 8 bits
give the width of a field, then come the 455 numbers, a field each). What is not a tile (names, trees, theorems) stands in the table as it is. `program/sheet_text.py` puts all
together, `program/tile_text.py` writes a tile in both forms.

**What repeats.** Every text comes out byte for byte on every machine: nothing is searched, no numerical library is used and no setting is needed. All 1,595,458 texts were written from these tables by this program and have the SHA-256 sums of the list.

**Where the numbers come from.** They were found once by a search: a zero followed by Newton steps to the middle of a tile, its polynomial of degree 3, the inverse of the
Jacobian matrix, then radii that pass the exact test; tiles that fail are cut in two. The search is not part of this folder: Lean tests every number anew, so it does not
matter how it was found. `program/encode_sheets.py` is the way from texts to a table.

**Data.** `data/index.tsv.xz`: box and the numbers of the tables that hold its files. The tables `data/tables/0000.xz` and following: 4,350 tables, 3.6 GB together (2.2 KB a file; 25,568,475 tiles). An `.xz` file holds one line of
JSON (names, system and number of tiles of each file, the way of each tile, and `odd`: the few numbers that differ, kept as they are), one line of hexadecimal digits (first the tiles of way 0
with 448 columns, then those of ways 1, 2 and 3 with 28 columns: the width of each column in bytes, then the columns, lowest bytes of all columns first, one byte a tile; whole numbers
x >= 0 stand as 2x, x < 0 as -2x - 1; the scales as their distance from the absolute value of the zero), then the texts with `@T@` (record) or `@P@` (hexadecimal number) in the place of each tile, one behind the other with a line `@@@` between them. All tables lie in 3 packs `data/tables-FIRST-LAST.zip` (FIRST and LAST = the numbers of the first and the last table in it), which the program reads as they are: put them into `data/`. `DATA.tsv` names them with bytes and SHA-256. The tables of the samples also lie in `data/tables/`, so that `make.sh` can be tried without the packs.

**Time and versions.** About 0.15 to 0.42 s for one file. `bash make_many.sh NAMES OUT` writes all files named in the list NAMES (one name a line) on all processors, 1 to 2 ms a tile on one
processor for ways 1 and 2, 10 ms for way 3; `python3 -I -B program/sheet_text.py --box BOX OUT` writes all files of a box. The program reads nothing outside this folder. Python 3.13 or later, standard library only (from 3.8 on
the program gives the same bytes, but a tile of ways 1 and 2 takes about 18 ms there, because one function of `math` is missing); all texts were written with 3.14 and once more, out of the packs, with the 3.13 of Debian 13. Lean 4.35.0. The files read nothing but their imports and start no program. The options of their compilation were not collected; the texts
themselves switch `Elab.async` off.

**Order of the steps.** The single steps in `program/small_inverse.py` and in one function of `program/tile_doubles.py` stand in the order in which the free libraries OpenBLAS and numpy take them,
so that the last digits are the same. Both files begin with the notices and licences (BSD) of these libraries.

**The head of the Tree files.** Its comment names, in short words, the first writer of the files and the programs that wrote the trees. They have no other meaning. They stay because Lean
stores this comment in the compiled file.
