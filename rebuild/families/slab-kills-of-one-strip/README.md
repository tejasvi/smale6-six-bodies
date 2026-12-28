# Slabs over the tube cells of the strips of chart S1

This folder writes 41,192 Lean files of the proof, names `MPC1.Gen.Prod<kind>.<S1 or S1T3>.L<line><N or R>. ..`, byte for byte as they were compiled. As texts they take about 20 GB packed, the largest one has 36 MB; the tables they are written from have 5.5 MB.

    bash make.sh MODULE OUT             one text, at OUT/<path of the module>.lean
    bash make.sh list FILE OUT LANES    the modules named in FILE
    bash make.sh all OUT LANES          all of them

## What a file says

A *strip record* is a certified family of roots of the equations over two parameters (chart S1); a *tube cell* encloses its six unknowns over one cell of the parameters. A *section* of a file takes the points that belong to this root with the two parameters in a box inside the cell and with s = sqrt(r_K), r_K the ratio m4/m0, in a slab (the set `S1SetTS`, on the partner side `S1SetTSN`), and proves the kill of that set: every end of a curve of solutions whose point lies in the set has the property that the proof wants of it (`RG.RestBoxKillAll`, conclusion `GBR9.Red9At`; three kinds of ends, `AnyIso`, `MonoACond` and `EqCubesAt`, are left out there). The theorem is called `kill` and is stated for the sign cases that the head lists, out of 48. For the points with |zeta - 1| < 1/2 there is another formula (`killNear`); beside it `kill` speaks about the points with |zeta - 1| >= 1/2. A file has 1 to 44 sections.

The proof of a section is one computation in whole numbers: Taylor models of order 2 with scale 2^80, over a tree of boxes. The file holds the trees, the literal values of the first stage and of the middle stage, and one small check for the kernel on every piece.

## The program

* `program/slab_writer.py` makes the same computation as Lean, cuts until every formula holds on every piece, and writes the section;
* `program/taylor.py`, `taylor_fast.py`, `taylor_four.py`, `line_programs.py`: the arithmetic in whole numbers;
* `program/twin.c`: the same arithmetic in C with GMP, about 150 times faster, number for number the same (`TW_CHECK=1` compares the two while it runs). `make.sh` compiles it into OUT; where there is no compiler or no GMP, plain Python does the work;
* `program/make_texts.py`: reads the tables, calls the writer for every section, writes two kinds of theorems in their faster form and joins the sections of a file;
* `program/stored_head.txt`: the lines of the head comments as the compiled files store them.

## The tables

* `data/sections.tsv.zst`, 250,333 rows, one a section: tube cell, slab, box, first division, sign cases and the marks of the form (the columns stand at the top of `make_texts.py`);
* `data/tubes.jsonl.zst`: the 9,070 tube cells (each one is a theorem of its own in the proof, modules `K03HGK3.TightB..`);
* `data/strips.jsonl.zst`: the 1,605 strips they lie on (base point, name of the root);
* the other files: the formulas of the tests as lists of steps, the same ones that stand in the Lean library.

## Does it repeat to the byte?

Yes. Nothing is searched by chance: every number is a whole number that follows from the tables. Floating point is used only to choose three powers of two, to round the ends of a slab, and for one bound (`Tval` in `slab_writer.py`, with a third power from the C library); all of them are written in the file. On a processor without a fused multiply-add (before about 2013) this bound gets another last digit in 19 of the 41,192 files; with it nothing depends on the processor. All 41,192 files were written again with this folder, through `make.sh`, and every one had the SHA-256 of the published list. Three machines with 64 processes each took 27 minutes.

**Reads nothing outside of this folder.** **Needs**: bash, zstd, Python 3.9 or later without further packages; for speed a C compiler and GMP. **Time**: with the C part 1 to 40 seconds for one file, 8 seconds in the mean, all together about 90 processor hours; memory below 1 GB.

**Options** that stand in no text: `--threads=1 -DElab.async=false`. While they are compiled the files read nothing but their imports; the largest ones need 10 to 20 GB of memory.

The other files of the package MPC1 (closing files of a line, cells that die at once, sign tests, general theorems) are not made here; they go out as texts.
