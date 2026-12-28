# Tiles of the moving frame: the files MMU_<tag>_* and MMS_<tag>

In the interior of one region of the proof all solutions of the seven equations are followed over boxes in three real parameters: two masses m1, m2 and the size parameter T. One tile belongs to one box of masses and one root of
the base equation and covers a range of T. A tile cuts its box into cells. Over each cell every one of the 120 classes of solutions is enclosed in a tube, a polynomial centre with a rigorous radius, alone or together with one or
two classes that lie close to it, and an integer test shows that no solution inside the tube is a configuration that the theorem has to exclude.

| file | what it holds |
|---|---|
| `MMU_<tag>_X`, `P`, `H` | the parameters of the cells as packed polynomials, the tube of the base root |
| `MMU_<tag>_V` | the numbers of class tubes and their closed checks (integers only) |
| `MMU_<tag>_S`, `L`, `Q`, `W` | the statements about single classes, about pairs and about groups of two or three close classes |
| `MMU_<tag>_T` | the statement of each cell: the tubes of the classes that it closes, with their parameters and tests put together |
| `MMU_<tag>_Y`, `MMS_<tag>` | the tubes over a cell lie apart from each other, so all 120 classes are counted; the closing theorem of every leaf of the tile: no configuration that the theorem has to exclude has its base root in the rough tube of this root, as long as that is the only root of the base equation in the tube |

## How to make a file

    PYTHON=/path/to/python3 bash make.sh MMU_pm15m14_0_1_V0 OUT

writes the Lean texts of the whole tile to OUT, because they come out of one calculation. THREADS=n sets the number of processes, TILE_WORK the folder for the work files; with TILE_MEND=0 a text that has another sum at the first try is only named and not mended (for a quick
look at many tiles). make.sh reads nothing outside this folder. MAP.tsv and `names/`
name the 2,024,684 files that come from here. Four folders give other files of this kind as texts: tiles-interior-as-texts (15,828 files: 193 tiles whose record is lost, and six single files that this program does not write), tiles-that-the-program-does-not-write-as-texts (3,368,476 files), single-files-as-texts (73,193 files) and single-files-as-texts-second-part (six files of one strip); see the end of this page.

## How it works

The search for the cells took weeks and is not repeated. Its result is kept in `data/`: for every cell the classes that are closed on it, each with its chart and its start value at the centre of the cell, pairs and groups with the
coordinates of their common tube. From there `program/replay.py` computes the tubes again: the root of the base equation at the centre of every cell, followed from the same point and in the same steps as in the search (it comes out the same to the
last bit), Newton's method, the fit of the polynomial centres, rounding to integers, and the exact tests in integer arithmetic. `program/finish.py`
writes the texts and `program/separate.py` the closing files.

The planner went through 162 editions while the tiles were made. 125 of them stand in `program/planner/editions/`, named by the first 16 digits of their SHA-256; the record of a tile names its edition. Three of them import a helper program that is not in this folder (see the end of "What was tested"). For five others
(4,428 tiles) the record names an edition of the folder that gives the same texts; for the rest the newest edition is used, and the sums of the texts show whether that is enough.
The early editions (tiles whose tag begins with k) do not round the radii of the tubes, so there every binary digit counts; `program/engine/early_track.py` holds Newton's method
and the way of a class over its cell with the arithmetic of that time.

The records of all tiles are the fourteen tables `data/tiles_00.xz` to `data/tiles_13.xz`, 13.6 GB together (DATA.tsv lists them); `data/index.tsv.gz` says where the record of a tile begins. `data/samples.xz` holds the records of the
tiles in `samples/`, so these can be made without the large tables. The eleventh
table holds the records of 10,541 strips of masses for which the search followed the root of the base equation from the centre of the strip; the setting `way` in the record says so. The tables `tiles_11.xz` and `tiles_12.xz`
hold the records of 5,809 strips, most of them made with an edition of the planner that is lost: 1,017 have the setting `way`, 4,428 the name of another edition, and 364 a second plan that is tried when the first does not give every text. `tiles_13.xz` holds four
kinds of records. In 29 tiles the sums of 60 files were put right: they had been those of a text that is not the compiled one, mostly from another run of the planner, in a few files with a pair of solutions that had gone back to its older check. In seven tiles the edition of the planner needs a program that is lost, and the record names another edition that gives
the same texts. And 372 tiles had been written twice: the record keeps only the sums of the first writing, from which the published files come, and names its layout; with both the program wrote both and now and then took the wrong one. For 14 of these tiles the index still names the older record with both: in one of them some of the published files come from the second writing, and the files of the others that are named here were written with the older record. In 68 tiles that had been planned more than once the plan whose number of cells fits the published files stands first. The records also hold the first 16 digits of the SHA-256 of every file of the proof, and a text is written only when it has these digits. Nothing else decides, and nothing of this is taken on trust: Lean checks every file.

## The last digit

The numbers are computed in floating point first and then rounded, and now and then a value lies so close to the middle between two roundings that the last binary digit of the arithmetic decides. So the program starts from the very digits of the
search (the start values are kept to the last bit, and the root of the base equation is followed again in the same steps) and goes through the same operations, with the functions of the planner; numpy is kept to one thread and to one kind of
processor instructions. Then a tile comes out whole at once. If it does not, two other kinds of instructions are tried, because some tiles were made on other processors.

Where a file still has another sum (the start values of pairs and groups are kept in combined coordinates, and another numpy may compute otherwise), the classes of this file are computed again from start values that are moved by some units of the
last digit, and the sum of the file says which outcome stands in the proof. The same is done for the parameters of a cell, for the tube of the base root, and for the order of cells that begin at the same place.

## What is needed

Python 3.13 with numpy 2.5.5, scipy 1.18.1, mpmath 1.3.0, gmpy2 2.3.2 (other versions near these were not tried on whole tiles), half a GB of memory for a small tile; the need grows with the record of the tile (last
column of `data/index.tsv.gz`): some 4 GB for a record of .2 MB, 13 GB for 1 MB, then 8 to 12 GB for each MB more; the largest record of a tile that is named here has 10.2 MB. A processor with fused multiply-add (since about 2013). The environment that
finish.py sets keeps numpy to one thread and to one kind of processor instructions; if a tile does not come out whole two other kinds are tried, for which the processor needs AVX-512. On a processor without it such
a tile does not end: its worker processes are stopped by the processor and the program waits for ever without a word. Give the call a time limit there, or use the program rebuild.py of this release, which ends a program that has stood still for
30 minutes.

A C compiler (cc or gcc) is not needed, but it makes the program three to nine times faster: `program/engine/model_product.c` (the tests in whole numbers) and `early_newton.c` (Newton's method of the early editions) are compiled into the work folder at
the first call. Both give the same numbers as the functions in Python, bit for bit; a trial at the start compares them, and TILE_C=0 leaves them out.

## Time

With the C functions a third to a half of a processor second a class of solutions, about one and a half in the early tiles, and some forty seconds a tile for the start; without them one to three, and five to eight in the early tiles. Where the texts were written by an older writer (the program names it as `editions/..` while it writes) add two to three seconds a file, in one process. A small tile
(8 to 50 files) takes about a minute with 8 processes; `np01p03_3_0` with 1,118 files and 8,042 classes takes 2,800 processor seconds for the numbers. The 45,114 tiles that are named here, whole or in part, hold 31 million classes over 9 million cells: some 5,600 processor
hours for all.

## What was tested

All files that are named here were written once with this program from the records that lie here, on machines with some hundred processors each, and every one came out with the sum of the file of the proof.

Before that, 198 tiles made with 66 editions of the planner came out whole, 5,842 files, each with the sum of the file of the proof; the largest have 1,118 and 478 files. Of the first 69 tiles of a draw by lot over all sizes and editions 64 came out whole
at once, without any mending. A tile that does not come out whole says so in its last line and names the files: in these tests they were files of close pairs of solutions, and single files in a few tiles whose planner is not among the 125 editions.

The setting for the strips of the eleventh table was tried on 69 strips drawn by lot, with TILE_MEND=0: 65 came out whole at the first try, four lacked two or three files (a close pair or a group of solutions with another last digit).
The settings of `tiles_11.xz` and `tiles_12.xz` were tried in the same way on 115 strips drawn by lot, 66 of which had lacked files with the settings before: 105 came out whole without any mending, among them all 49 that had been whole before; ten still lack files. The 596 strips of these two tables whose files are named here were all written with them.
The records of `tiles_13.xz` were tried in the same way on 96 tiles that had been written or planned more than once: 73 came out whole without any mending, seven lack one to three files, and sixteen, all of them early tiles, gave none or only a part of their files, as before. The 221 of its tiles whose files are named here were all run with this table: all 20,347 files of them that are named here came out again.

3,368,476 files of this kind are given as texts in the folder tiles-that-the-program-does-not-write-as-texts and six single files in tiles-interior-as-texts; they are not in `names/`. These 3,368,482 files are of three kinds. 1,036 tiles (1,991,163 files) were changed after their first texts had been written, so that the record holds the last state of the plan only, or
their cells stand in another order, or their planner is of an older form. 2,185 tiles (1,327,446 files) are left out as a whole because the program needs much memory or many hours for them (432 of them have a record of more than 2 MB) or did not reach them before this list was closed.
49,873 files belong to 3,011 other tiles, of which this program writes the rest: mostly files of close pairs of solutions with another last digit. For such a tile the program also tries the files that are given as texts, with the mending that is described above, before it ends: of 82 such runs half took less than 14 minutes, the longest three hours. TILE_MEND=0 leaves this out, but at least a hundred of the files that are named here came out only with the mending. Many of the files that are given as texts do come out of this folder too, since the tables `tiles_11.xz` to `tiles_13.xz` are in; the bytes are the same then, but for seven files whose right text is among the corrections of this release.

73,193 files more, of 5,162 strips of the tables `tiles_11.xz` and `tiles_12.xz`, are given as texts in the folder single-files-as-texts. This program has written them once, and every one had its sum, but for most of these strips with the record that they had before the two tables were made. When 1,265 of these strips were run again with the record that lies here now, 13,475 of their 13,488 files came out again; 13 files of four strips did not (with the older record they do).

Six files of the strip `nm34p21_0_9015` of `tiles_12.xz` (MMS_nm34p21_0_9015 and MMU_nm34p21_0_9015_S1, S2, S3, T1 and V0) are given as texts in the folder single-files-as-texts-second-part. This program wrote them with their sums, but the record of this strip names, for the list of its files, an older edition of the planner, 012aa138cb54413d, which imports a helper program that is not in this folder (fastplan_v24x). That edition is used only when a text has to be mended. On a bare system with an AMD processor with AVX-512 only five of the ten texts of this strip came at the first try, and the call ended after about three minutes without writing any. Two more editions here need a helper that is not in this folder (9d6e01a8642f53f6: fastplan_v24x; 752f60c2358d82cb: fastplan_v34E). The records of 13 other tiles that are named here name one of these three editions; on that system all 13 came out whole, every file with its sum.

## Compiling

Lean 4.35.0 with the library files that the texts import, no special options. Within a tile the files X come first, then P and H, V, then S, L, Q and W, then T, then Y and MMS.

73,193 of the files of this family come as texts, in the folder `single-files-as-texts`: this program has written them once, but the record of most of them was changed afterwards (see the last paragraph of "What was tested").

6 of the files of this family come as texts, in the folder `single-files-as-texts-second-part`: this program writes them with other digits, or not at all.
