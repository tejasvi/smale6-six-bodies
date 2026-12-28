# kernel-over-compiled-files

A program that gives compiled Lean modules to Lean's kernel once more, many of them in one process, and writes one line for every module. `CHECK.md` says what is proved when it ends without a fault, and what it does not look at. Please read it first.

## What lies here

| folder | what it is |
|---|---|
| `program/one-thread` | the program `bulk`: `src/Bulk.lean`, `src/sha.c`, `build.sh` |
| `program/many-threads` | the same program with one thing more: `PT=n` gives one single module to n threads. Without `PT` every module goes the same way as in `one-thread`. It was written for single files of several gigabytes. |
| `program/lines` | `verdict_logic.cpp`: reads the lines of a whole run and the table of all modules and says whether every module has exactly one right line. Its head says how it is called. |
| `planted` | four sets of small files, right ones and wrong ones, each with a script that makes them, runs the program over them and compares the answers with the expected ones |

## Versions and building

Lean 4.35.0 on Linux, x86-64, with `lean` and `leanc` in `PATH`, and a C compiler.

    bash program/one-thread/build.sh        # program/one-thread/out/bulk
    bash program/many-threads/build.sh      # program/many-threads/out/bulk
    g++ -O3 -std=c++20 -pthread -o verdict_logic program/lines/verdict_logic.cpp

Building takes about half a minute. With gcc 15.2.0 the SHA-256 of the two programs are

    6e4354c312e5d4d88bcc801b5b48cd33790677e807aa72224de70dadd33f0195   one-thread
    294e6a7790083ac6b80eb19bea9a3e887ddb2e3b5dd328fe4f141342fe14c981   many-threads

the same as those of the two programs as they were used for the theorem. Another C compiler gives another sum, because `sha.c` is compiled by it. The first line of every result holds the sum of the program that wrote it.

## The planted cases

    bash planted/form/run_tests.sh     program/one-thread/out/bulk     # 56 cases: wrong logic, wrong calculations, a changed checker
    bash planted/by-pass/run.sh        program/one-thread/out/bulk     #  6 cases: files made with the kernel's check switched off
    bash planted/own-names/run.sh      program/one-thread/out/bulk     # 14 cases: names of the program itself, a wrong universe level
    bash planted/threads/run_K.sh      program/many-threads/out/bulk   # 150 cases: 1, 2, 16 and 64 threads

Each needs `lean` in `PATH`, takes a few seconds up to some minutes, writes a new folder `out` (or `outK`) beside its script, and ends with the line `ALL n AS EXPECTED`. The first three sets run with either program. `ANSWERS.txt` in each folder is what they said here.

## Time and memory

In the form `LOGIC=1` a small module takes a fraction of a second on one processor. Modules of 1.5 to 1.8 GB took 4 to 8 minutes on one processor, modules of 2.6 to 5.1 GB took 2 to 12 minutes with 72 to 80 threads. Memory: 1 to 2 GB a thread as a rule, up to 20 GB for a single large module, and up to 150 GB for one module with 72 threads.

## What does not repeat to the byte

Times, the number of the run (drawn by lot) and with them the last two columns of every line. Name, sum of the file, number of constants, verdict, number of equations and their sum repeat.

## What it does not need

No table of ours. It runs over any set of compiled Lean modules of this version whose imports are there.
