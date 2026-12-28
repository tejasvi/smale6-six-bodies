# Kills of the lifts of a pair of zeros: the earlier editions

This folder writes 132,929 Lean files of the package `NPKH2`: the waves whose names begin with `r` or `t` and a number. They are the older sisters of the files of the folder `pair-lift-kills` and are used in input 3 in the same way, below `CoreTopFinalV41`.

## What the files say

A *pair certificate* (package `MixPairCert`, written by the folder `pair-certificates`) encloses, over a box in three ratios of masses, a pair of zeros that lie close to each other. A pair has two *lifts*, `A` and `B`. For every lift there is one theorem:

    theorem kill : ∀ m, ∀ p ∈ HVRKM.CoreP.PairZM D m <lift>, ∃ B : Set RG.GPt, RG.RestBoxKillAll B ∧ p ∈ B

In words: every point that the certificate describes lies in a set in which no end of a curve of solutions lies, apart from three special kinds that other files treat. The proof is a tree of boxes; on each box one test closes it (the sign of a mass, a small size, or a list of sign conditions), and where the certificate is too coarse for the test, the text holds a fresh, sharper record of the zero over a smaller box.

A module name is `<package>.<wave>.<batch>_<number>` and what follows it. One job = wave, batch and number: a short list of lifts.

| ending | what the module holds |
|---|---|
| none | the theorems of the lifts of the job, one after the other; for a long proof its top |
| `P<nn>`, `S<nn>` | subtrees and lemmas of a long proof |
| `Q<nn>` | fresh records with their tests |
| `_s<k>` | the k-th lift of the job by itself |

## How to call it

    bash make.sh NPKH2.t01.cpL1135_904001 OUT

writes the module and all other modules of the same job below `OUT/`. So name each job once when several calls run side by side into one `OUT`: two calls for the same job at the same time share its work folder, and the slower one can then report that a text is missing although all files are there. A job took 38 seconds in the middle and 6 minutes at nine of ten, on machines that had other work beside it; the longest took 3.5 hours.

* The program reads the Lean texts of the certificates, all of them modules of the proof, written by the folder `pair-certificates`: `MixPairCert/pk../K....lean`, and the numbers of its zero pairs out of the bundle `MixPairCert/pk..B/DB_....lean`. It looks for them in the folders of `CERTS` (colon between), then below `OUT` itself, then in `data/sample-certificates`, where those of the samples lie. `INPUTS.tsv` says the same for a program.
* `KIT=<folder>` keeps the program laid down and compiled for many calls. `PYTHON=<program>` names another Python. `POOL=16` lets up to sixteen processes share the search of one large lift: with one queue for all of them where the edition has a second file `program/w/<edition>P.py` or a queue of its own (switch `PK_TOK`), otherwise by giving the halves at the first cuts to processes of their own. The text is the same.
* All jobs, 32 at a time:

      export KIT=$PWD/kit CERTS=<folder of the certificates>
      bash make.sh NPKH2.t01.cpL1135_904001 OUT
      zstd -dc data/jobs.tsv.zst | cut -f1 | sed 's/^/NPKH2./' | xargs -P 32 -I{} bash make.sh {} OUT

It needs Python 3.14 with numpy, mpmath, sympy and python-flint, gcc 15 with GMP and zstd, and for the jobs with the code `a` or `b` a processor with AVX-512. A job takes half a gigabyte to two gigabytes of memory.

## How a text is made

1. The writer, `program/w/<edition>.py`, reads the numbers of the certificate and searches the tree of boxes: at every box it tries the tests, and where none holds it halves the box or makes a fresh record. Then it writes the tree as definitions and lemmas and the closing theorem.
2. The steps behind it (`program/write_job.py`): whole subtrees of a long proof go out into modules of their own (`program/subtrees.py`), short proofs are put together into one module.
3. Subtrees of the same weight: the tool of that day took them in the order in which Python handed out a set, another one in every run. So the order that the files have is kept in the table (last column, 468 jobs).

The files were written within one day while the writer was still being improved: 25 editions of it are in use here. They differ in the tests they know, in the order in which they try them and in small things of the text. `data/settings.json` names for every edition its file and its switches. In 20 jobs an earlier edition had tried the same lift that day on the same machine, and some answers of its helpers were used again; `data/answers.jsonl.zst` holds these 271 answers.

## Where the data come from

`data/jobs.tsv.zst` has one line for each of the 17,570 jobs: job, edition, processor, steps, keys, lifts in their order (`K1W160_024.c2A` = certificate `K1W160_024` of the batch, zero pair `c2`, lift `A`), files, order of the subtrees. The keys are the settings of the search (largest number of halvings and the like). `rule` 1 begins with the second of the writer's three search rules: in these jobs the first one had run into a time limit that day. This setting is an addition: one line in `program/w/v38.py` and in `program/w/v38P.py` reads it. The other writers have the code of that day, only names in them were changed. Everything else is computed. Twelve jobs were made once more that day under the name of another wave, with one or two of their parts exchanged; the closing file of such a job takes the other parts from the old wave. Their 30 files are stored here as they are, in `data/texts.tar.zst`; `make.sh` copies them out.

Processor: fresh records and the leaves for far boxes are fitted with a linear algebra library, and their last digits hang on it. `d` = made without AVX-512, `a` = AMD with it, `b` = Intel with it. The program sets the library so that one machine with AVX-512 gives all three. Jobs by code: 12,485 with `a`, 4,435 with `b`, 638 with `d`; fresh records are in 1,335 of them with `a`, 329 with `b`, 61 with `d`. For many jobs all three codes give the same text; the table names one that is right.

## What repeats to the byte

Every one of the 132,929 files came out with its published sum. The jobs were written with the programs of this folder while edition and settings of each job were looked for: a second program, not needed any more and not in this folder, tried editions one after the other and compared the SHA-256 sums. After that `make.sh` itself wrote 347 jobs once more, drawn by lot, with 2,764 files: all the same. Long searches were shared among processes with `POOL`. For the editions 38, 52 and 53 we wrote twelve jobs with 174 files both with the queue and without it: the same texts.

The search uses floating point numbers before every exact test. Our bytes came from Python 3.14.4, numpy 2.5.3, mpmath 1.3.0, sympy 1.14.0, python-flint 0.9.0 and the C library glibc 2.41 to 2.43. With another library the last digits of a start value can differ. Then the text is another one; it proves the same theorem. With Python 3.13: of 56 jobs drawn by lot and written with Python 3.13.5, 55 gave the published sums, and one (`NPKH2.t918.cpL2067_968002`) had other last digits in 16 of its 348 files; under Python 3.14 this job is right as well.

`program/ka`, `program/c` and, but for three more start scripts, `program/kb` are the ones of the folder `pair-lift-kills`, and so are the certificates; `program/older` holds the helpers of the editions before 46.

Lean reads no other file and starts no program while it compiles these texts. The comment at the head of a text names the program that wrote it.

**Helper constants.** Texts of `NPKHL`, `NPKH2` and `NPKHR` that stand above the module `FEJ.FastJ1` (here 1,605 texts: the job `NPKH2.t934.cpL0050_963001` with its 1,001 files and the 604 files of the wave `NPKH2.t938`) make helper constants whose names hold a hash over all fast forms registered in the modules below. To get exactly the constants of the proof, compile every text of these three packages with four modules below that they do not use as empty files: `FEJ.FastJ1`, `FEJ.FastK1`, `RCEP.FastP1`, `RCEP.FastQ1` (an empty file is what Lean writes for the text `prelude` alone). With all four as they are, the texts compile as well and prove the same theorems, but many make helper constants more under other names. Tried on 52 texts of 18 waves of the three packages: with the four empty modules each gave the constants of the proof; with the four as they are 29 of them made 530 to 1,174 helper constants more.

4 of the files of this family come as texts, in the folder `single-files-as-texts-second-part`: this program writes them with other digits, or not at all.
