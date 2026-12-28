# Kills of the lifts of a pair of zeros

This folder writes 3,762,338 Lean files of the packages `NPKH2`, `NPKHL` and `NPKHR`: the modules whose names begin with `NPKH2.nr..`, `NPKHL.nr..` or `NPKHR.nr..`, 12,160 of them left out (their names stand in `names/left-as-texts.txt`). They are used in input 3, below `CoreTopFinalV41`.

## What the files say

A *pair certificate* (package `MixPairCert`, written by the folder `pair-certificates`) encloses, over a box in three ratios of masses (`rho2 = m2/m1`, `rho3 = m3/m1` and `s` with `s^2 = m4/m0`), a pair of zeros that lie close to each other. A pair has two *lifts*, `A` and `B`; they differ in one sign. For every lift there is one theorem:

    theorem kill : ∀ m, ∀ p ∈ HVRKM.CoreP.PairZM D m <lift>, ∃ B : Set RG.GPt, RG.RestBoxKillAll B ∧ p ∈ B

In words: every point that the certificate describes lies in a set in which no end of a curve of solutions lies, apart from three special kinds that other files treat (`RG.RestBoxKillAll`). In `NPKHL` the theorem is called `kill_lpq` and rests on a narrow record of the whole pair. The files above read nothing of these modules but these theorems. The proof is a tree of boxes. On each box one test closes it (the sign of a mass, a small size, or a list of sign conditions); where the certificate is too coarse for the test, the text holds a fresh, sharper record of the zero over a smaller box and tests that.

A module name is `<package>.<wave>.<batch>_<nn><letter><rest>`. One job = wave, batch, number and letter: a short list of lifts. The letter tells the edition of the program:

| letter | program | files | what is special |
|---|---|---|---|
| none | `writer_c` | 406,724 | the earliest; mostly one module for the whole job, else `_g<k>`, and a long text by itself: `_b<k>` with the parts `_b<k>P01`, .. |
| `n` | `writer_b` | 146,071 | |
| `m` | `writer_a` | 858,134 | |
| `x` | `writer_a` | 2,196,779 | one import line more in texts that call the tactic `fastk` |
| `y`, `w` | `writer_d` | 52,198 | lifts of certificates of width 192 |
| `z` | `writer_e`, `writer_f` | 102,432 | one heavy lift a job; parts `P..`, `Q..`, numbers of a narrow record `R..` |

Several short proofs stand one after the other in one module (`<job>`, `<job>_g<k>`); a long proof has a top `_c<k>` and parts `_c<k>Q<nn>` (without a letter: `_b<k>` and `_b<k>P<nn>`).

## How to call it

    bash make.sh NPKH2.nru413.cpL997950_00x OUT

writes the module and all other modules of the same job below `OUT/`. Half of the jobs take less than half a minute, some take ten minutes and more, on one processor core (`y`, `w` two, `z` up to sixteen). One job can need several GB of memory. If a lift stays without a text, the last line says why.

* The program reads the Lean texts of the certificates, all of them modules of the proof, written by the folder `pair-certificates`: `MixPairCert/pkcp../K....lean`, and the numbers of its zero pairs out of the bundle `MixPairCert/pkcp..B/DB_....lean`. It looks for them in the folders of `CERTS` (colon between), then below `OUT` itself, then in `data/sample-certificates`, where those of the three samples lie. `INPUTS.tsv` says the same for a program.
* `KIT=<folder>` keeps the program laid down and compiled for many calls. `PYTHON=<program>` names another Python.
* `TIME=60` makes the time limits longer. In our own runs the writers gave a lift up after 240 to 1,500 seconds; `make.sh` allows sixteen times as much, `TIME=60` sixty times. If a module does not appear and the last line speaks of the time limit, please use it.

It needs Python 3.14 with numpy, mpmath, sympy and python-flint, gcc 15 with GMP, zstd, and for the jobs with the code `a` a processor with AVX-512.

## Where the data come from

`data/jobs.tsv.zst` (7 MB) has one line for each of the 2,426,992 jobs: wave, job, letter, a short code of its settings, the lifts in their order (`K1W160_024.c2A` = certificate `K1W160_024` of the batch, zero pair `c2`, lift `A`), and how its texts are divided: for the letters the number of parts of each long proof (`c1:9` = nine parts); for 9,980 jobs without a letter which lift stands in which module (`t=1+2,g1=3+4,b7:41=5`: the first two lifts in the module of the job itself, the next two in `_g1`, the fifth in `_b7` with 41 parts; `b3:4/b1=1`: four parts `_b3P..`, closing part `_b1`; a lift that is not named there stands in none of the files). The other 191,540 jobs without a letter, whose column is empty, hold all their lifts in one module. The lifts of a job with a letter are those that stand in its files; in 6,721 jobs a number between the files is missing (`_g1` is there, the first module is not): their lines name the lifts of the missing file too, and the program writes that file as well. Everything else is computed: the program reads the numbers of the certificate and searches the tree of boxes itself.

The code: `1` = very large texts were allowed. `s` = the search tries leaves of the kind "sizes" too. The writers switched this on by themselves where a certain module of the library was at hand, on thirteen of our 144 machines: 440,686 jobs, of which 10,843 show such a leaf. `a`, `d` = the processor: fresh records are fitted with a linear algebra library, and their last digits hang on it. `d` = made without AVX-512, `a` = with it. The program sets the library so that one machine with AVX-512 gives both.

The numbers of parts also tell the width of the parts: the first jobs were cut into parts of half the weight, and the program tries both.

## What repeats to the byte

* When this page was closed (December 27, 2026), 3,752,413 of the 3,762,338 files had been written again and compared with the published list of SHA-256 sums: all the same. The other 9,925 files, of 33 jobs, had not been compared yet. 140 files of 11 jobs had first come out otherwise, because the line of their job in an earlier edition of this table was wrong; written again with the lines of this edition, all 140 are the same. 24 files of 2 jobs that no line of the table cures (`nrq32.cpL28069_22n`, `nru419.cpL121905_04y`) were taken out of this folder; they lie as texts in `single-files-as-texts`. A first draw of 6,454 jobs of all letters out of 465 waves (19,766 files, every one with the same bytes) was made with certificates written anew by the folder `pair-certificates` for more than 5,500 of the jobs.
* The search uses floating point numbers before every exact test. Our bytes came from Python 3.14.4, numpy 2.5.3, mpmath 1.3.0, sympy 1.14.0, python-flint 0.9.0 and the C library glibc 2.41 to 2.43. With another library the last digits of a start value can differ. Then the text is another one; it proves the same theorem.
* `CORE_LOADER="<loader> --library-path <folder>"` starts the compiled core with another C library than the one of the system.
* The ten small C parts come out byte for byte as the ones that we used, with gcc 15.2.0 and the options in `program/build.sh`.
* `make.sh` may write a module more than the proof uses: a lift that was closed elsewhere that day.

## What is not here

The 12,160 names of `names/left-as-texts.txt` lie as texts in four other folders: the edition `o` and the lifts that were taken out of their groups one by one (11,521) in `lift-kills-one-edition-and-single-lifts-as-texts`, 589 in `last-texts-of-the-lift-kills`, and 26 in `last-texts-of-the-lift-kills-second-part`: in seven heavy jobs the closing part stayed so long that branches of its tree were put into parts of their own; this program writes their closing part undivided. 24 more, of 2 jobs whose files the program does not write as they were published (`nrq32.cpL28069_22n`, `nru419.cpL121905_04y`), lie in `single-files-as-texts`. All modules of the three packages without `nr` behind the point (1,081,538 files, older editions) are treated in the folders whose names begin with `older-`.

In 30 waves files of the program and texts of the last folder stand side by side; there `MAP.tsv` counts the program's files by the lists `names/..-of-30-waves.zst`.

Lean reads no other file and starts no program while it compiles these texts. The comment at the head of a text names the program that wrote it.

**Helper constants.** Texts of `NPKHL`, `NPKH2` and `NPKHR` that stand above the module `FEJ.FastJ1` make helper constants whose names hold a hash over all fast forms registered in the modules below. To get exactly the constants of the proof, compile every text of these three packages with four modules below that they do not use as empty files: `FEJ.FastJ1`, `FEJ.FastK1`, `RCEP.FastP1`, `RCEP.FastQ1` (an empty file is what Lean writes for the text `prelude` alone). With all four as they are, the texts compile as well and prove the same theorems, but many make helper constants more under other names. Tried on 52 texts of 18 waves of the three packages: with the four empty modules each gave the constants of the proof; with the four as they are 29 of them made 530 to 1,174 helper constants more.
