# whole-environment-load

A program, `fastcheck`, that puts the constants of ALL modules below a compiled Lean module into one environment, as `import` does, and gives chosen modules to Lean's kernel over that environment. `CHECK.md` says what is proved when it ends without a fault, and what it does not look at. Please read it first.

## Why it exists

Lean's own `import` builds the two tables of an environment (name to constant, name to module) with one thread. For 152 million modules with 29 billion names that takes days and more memory than a machine has. `fastcheck` builds the same tables with many threads, in parts that go to a disk, and then proves them right with Lean's own look-up function: every constant of every module is asked for by its name and must come back as the very object of its file. The kernel, the rule for a name that comes twice, the look-up and the hash function are Lean's own.

For sets of a few million modules the folder `kernel-over-compiled-files` is the simpler tool. This one answers what only the whole environment can answer: do all modules fit together, and does the last theorem stand over them.

## What lies here

| file or folder | what it is |
|---|---|
| `program/whole-form/FastCheck.lean` | the main program as it loaded the closing theorem with everything below it: every calculation carried out |
| `program/both-forms/FastCheck.lean` | the same with one thing more: with `FASTCHECK_LOGIC=1` the second pass leaves closed calculations out and counts them |
| `program/ftab.c` | builds the tables with many threads |
| `program/fmap.c` | maps the files, puts the modules in Lean's order, holds large tables in parts on a disk, checks at the end that no file has changed |
| `program/fp.h`, `program/shastr.c` | small helpers |
| `program/build.sh` | builds both programs |
| `program/table.sh` | writes the table (module, path) of folders with compiled files |
| `program/mkroot.lean`, `program/imports.lean` | write a module with a given import list; print the import list of a compiled module |
| `planted` | files with one fault each, and right ones; none is delivered compiled, `run.sh` makes them, runs both programs over them and compares with `EXPECTED.tsv` |

## Versions and building

Lean 4.35.0 on Linux, x86-64 (a processor with AVX2), `lean` and `leanc` in `PATH`, and gcc.

    bash program/build.sh            # program/out/fastcheck-whole, program/out/fastcheck-both; about a minute

With gcc 15.2.0, and the Lean toolchain at the path where ours stood, the two programs come out as those that did the real runs, byte for byte:

    e923388183554b5f5e05885d61f9cb190fb19c69bc42323a756437d260e37fff   fastcheck-whole
    b9ba79c8646addf14c197a0c4305b548e0a8bb00cfb9163c4c67288331b317fd   fastcheck-both

`leanc` writes the path of the toolchain into a program, so with another path the sums are others. What does not depend on the path is the C text that `lean -c` makes: SHA-256 begins with 070b330521354ea8 for `whole-form` and dd264b0979c7b834 for `both-forms`. In the texts here only comments differ from those that were used.

## A first run

    export LEAN_PATH=$(lean --print-prefix)/lib/lean        # and Mathlib with its packages, if your modules import it
    bash program/table.sh /your/compiled/files > table.tsv
    program/out/fastcheck-whole --threads 16 --table table.tsv --top-file /your/compiled/files/Your/Last.olean Your.Last

Library modules get no line in the table; Lean's own reader reads them from `LEAN_PATH`. For small sets add `--compare`: Lean's own `finalizeImport` then runs as well, and both tables are compared entry by entry.

## The planted cases

    bash planted/run.sh program/out          # 115 answers, about a minute, 8 GB of memory; last line ALL 115 AS EXPECTED

## Switches for large sets (environment variables)

| switch | what it does |
|---|---|
| `FASTCHECK_SMALL=3` | of every name only a head of 32 bytes stays in memory, the texts stay in the files; two passes over the files. Nobody may write to the files during the run; at the end every file is looked at again (device, inode, size, change time) |
| `FASTCHECK_SLOTS=33` | 2^33 places in the table in place of Lean's own number (Lean's look-up takes the place from the size of the table, so it finds every name) |
| `FASTCHECK_LAZY=1`, `FASTCHECK_PROCS=16` | files are not kept mapped; the second reading runs in 16 child processes |
| `FASTCHECK_PARTS=2`, `FASTCHECK_STORE=folder` | the table in 2 parts, one after the other in memory, the others on a disk |
| `FASTCHECK_STAGES=2`, `FASTCHECK_EARLY=root.olean`, `FASTCHECK_GO=file`, `FASTCHECK_ROOMROWS=n` | two stages: everything below `root` is loaded and asked for first; the program waits until the file GO exists (three lines: table, module, file of the last text), then only the new modules (at most n) are added. The list of modules of the text must begin with that of the root |
| `FASTCHECK_SCRATCH=folder` | place for files whose load address is taken |
| `FASTCHECK_LEANREADS=file` | names of modules that were compiled with Lean's module system (files `.olean.private` and so on beside them): Lean's own reader takes them, they get no line in the table |
| `FASTCHECK_ALSO=file` or `imports` | the second pass, see `CHECK.md` |
| `FASTCHECK_TIMES=1` | a line for every module of the second pass as soon as it is through |
| `FASTCHECK_IO=n` | threads for work that waits for disks |

## Time and memory

The load of the closing theorem: 152,447,145 modules, 28,944,947,522 names, 288 processors, 2.2 TB of memory: 28 minutes until all files were read once, 2 hours 36 minutes until every name had been asked for and the last theorem stood, 2 hours 52 minutes in all, at most 1.4 TB. Before a large run `vm.max_map_count` has to be above the number of modules (without `FASTCHECK_LAZY`), and nothing else should read the same disks.
Small sets: 0.8 million modules with 87 million names in 4 minutes and 78 GB.

## What does not repeat to the byte

Times, the order of the lines of the second pass, and the digests of the tables when the number of places or parts is another one. Numbers of modules, names, doubled names and constants, and every verdict repeat.

## What it does not need

No table of ours. It runs over any set of compiled Lean modules of this version whose files are there.
