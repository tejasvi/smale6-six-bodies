# Kills of rest boxes in one region: as texts

These are texts, not a program: 26,652 Lean files of input 3, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. They stand below the theorems `RADL.R.<case>.<window>.kill` and so below `NSTG1RGA.GroupV1`.

## What the files say

The names are `RAEB.<case>.<window>.<file>`. There are seven cases (`F1_59_0`, `F7_46_0`, `F7_46_1`, `F8_40_0`, `F16_32_0`, `F17_28_0`, `F23_53_0`) and 520 windows in all. A window is one interval of the scale together with one or a few values of a label; the windows of a case overlap and cover its range of the scale without a gap. For each window there are

* `Data`: definitions: the boxes and sub-boxes of the window, their scales, the lists of steps, and (in small windows) the intermediate values,
* `DataM<n>` (9,721 files): the blocks of one long list of intermediate values: values, first and second derivatives and error bounds, all as integers. Large windows have many blocks, small ones none,
* `K<n>` (15,891 files): the tests, one theorem for each stage and each box or sub-box. A test runs the steps of a stage again in whole numbers over the box and asks that the results lie inside the stored intermediate values (`stage1bK`, `stage2A3K`), or decides the formulas of the last stage from them (`stage2BqK`). The theorem says that the test gives `true`; the kernel evaluates it (`by decide +kernel`),
* `Hok2`: two theorems that collect the tests of the window: `hok1`, the first stage for every box, and `hok2`, the further stages for every box and every sub-box.

From `hok1` and `hok2` the file above, `RADL.R.<case>.<window>.kill`, concludes `RestBoxKillAll` for the set of the window: for all masses, every curve end whose gauge point lies in the set has the property `Red9At`, unless one of three conditions holds for it (`AnyIso`, `MonoACond`, `EqCubesAt`).

## Where the numbers come from

One program printed the files. It reads a table of boxes, evaluates the same formulas as the kernel in whole numbers and writes every intermediate value down. It is a long program that needs its tables and more than an hour for a large window, so the texts go out as they are.

## Size

13.9 GB plain and 1.44 GB packed in all (sorted by name, long window). On the average a `K` file has 287 KB, a `DataM` file 751 KB, a `Data` file 607 KB (the largest 4.9 MB) and a `Hok2` file 3.4 MB (the largest 56 MB), all plain. The integers in `DataM` and `Data` make up more than nine tenths of the packed size. All 26,652 texts were held against the list and read back out of the packs.

## Heads

The first comment of `Data` and `DataM` files names the programs and their makers. It is part of the compiled file and stays as it is.

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false`, as in `MAP.tsv`. A file takes some seven minutes on average and up to some 17 GB of memory; `K` files are the slow ones. The files read no data file.
