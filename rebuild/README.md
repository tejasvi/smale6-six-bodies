# How to rebuild the proof

The full proof consists of 152,435,735 compiled Lean files, the closing text among them. This folder holds, or names,
what is needed to make them again: the Lean texts of the files that belong to no large family, and for the large
families either the program that writes the texts or the texts themselves.

| files of the proof | how many | what is here |
|---|---|---|
| the library: definitions, general theorems, the files that join the parts, and some small families | 360,565 (0.2 percent) | the Lean texts, in 35 packs (23.2 GB; most of their names begin with `library`) in the Zenodo record https://doi.org/10.5281/zenodo.25680065 and at the release [`texts-v1`](https://github.com/tejasvi/smale6-six-bodies/releases/tag/texts-v1) |
| made by a program that writes the same texts again | 124,863,175 (81.9 percent) | the program and its tables, in `rebuild/families`; the larger tables are attached to the release [`tables-v1`](https://github.com/tejasvi/smale6-six-bodies/releases/tag/tables-v1) |
| made by a program that searches the numbers of a box anew | 201,280 (0.1 percent) | the program; the file has the same name and proves the same statement, the numbers in its proof can be others |
| made box by box by a program that searches the whole box anew | 452,685 (0.3 percent) | the program; the theorem of the box that the rest of the proof uses is the same, the files inside of the box can be others |
| given as texts | 26,541,620 (17.4 percent) | the Lean texts, in 1,231 packs (1,231.4 GB) attached to the releases [`texts-v1`](https://github.com/tejasvi/smale6-six-bodies/releases/tag/texts-v1), [`texts-v2`](https://github.com/tejasvi/smale6-six-bodies/releases/tag/texts-v2) and [`short-files-v1`](https://github.com/tejasvi/smale6-six-bodies/releases/tag/short-files-v1) of the repository |
| assembled from compiled files | 16,410 (less than 0.1 percent) | the program that assembles them and the names of their parts, 5,089,217 files, for which the same holds |

"Files" counts files of the list in [`files`](../files). `MAP.tsv` has one line for each family of names: the folder,
a pattern for the names, the number of files, how they are made, what uses them, the options with which they were
compiled, and one sentence on what such a file says. Every name of the list stands in the library, in the lists of the
texts, or in exactly one line of `MAP.tsv`.

## One file, with everything below it

The programs were written for Linux on x86-64 processors of AMD and Intel with AVX2 and a fused multiply-add (since
about 2013) and tested there. Where a page says every processor or every machine, it means these; ARM processors and
other systems were not tried. On an older processor some of them come out with other last digits, because the C
library then takes other steps; in a trial of 19,043 files from 253 folders this happened in 14 of the folders. On an
AMD processor without AVX-512 we tried 596 of the 601 folders that had a program then, some 13,000 files drawn at
random: 532 folders gave the published bytes for every file. 23 folders write some of their files with other last
digits there, as their pages say; Lean accepted 255 such files that were tried and refused only light certificates
(`FWSG.L..`) of `cells-of-the-mass-ratios`, nine of ten. 23 folders need AVX-512 for some of their files. In 16
folders some of the drawn files did not come, because their time was up or a table was missing there, and all that
came had the published bytes; in the last two a file came out otherwise for a reason other than the processor. On an
Intel processor with AVX-512 we tried 496 of the folders, some 3,800 files drawn at random: 487 folders gave the
published bytes for every file, and in eight some files come out with other last digits, as their pages say. In the
last one, `tiles-by-following-the-roots`, one of three files was not through after two and a half hours. The files of
one piece compare numbers with each other, so write a piece whole on one machine, or take all its files from the packs
if they lie there. What Lean checks does not depend on the processor.

You need Lean 4.35.0 with Mathlib (`lake exe cache get` in [`statement`](../statement) fetches both), Python 3.11 or
later (where the page of a folder names an older version, take its newest patch release, 3.10.7, 3.9.14 or later), a
C++ compiler and `zstd`. Everything was run with Python 3.13, but for `tubes-round-one-zero`, whose listed bytes need
Python 3.14 (its page says what comes out with 3.13); an older version does where the page of the folder names one. To
write every file you need Python 3.13 or later with numpy, mpmath, python-flint, sympy, gmpy2 and scipy, gcc and g++
(14 or later, with OpenMP and libquadmath), the headers of GMP, FLINT and Python, and the commands `zstd`, `xz` and
`perl`; most folders need only a part of this, their pages say which.

```
python3 rebuild.py fetch lists --lists LISTS                    # the lists of the whole proof, some 19 GB
python3 rebuild.py plan  OUT NAME --lists LISTS                 # which files are needed, and how each text is made
python3 rebuild.py fetch OUT                                    # the packs of texts and the large tables that the plan needs
python3 rebuild.py texts OUT --lists LISTS                      # write the texts, compare their sums
python3 rebuild.py build OUT --lake ../statement --jobs 8       # compile them in order, compare the compiled files
```

Unpack this repository below a path without blanks and colons, and choose such paths for `OUT` and `LISTS` too. The
disk has to tell upper and lower case apart, as those of Linux do: the names of 16,437 files differ from the name of
another file only there, and on the usual disks of macOS and Windows one of the two takes the place of the other
without a message. `OUT` is a new folder, `NAME` the name of a file in the list; several names can be given, or
`@FILE` with one name a line. `LISTS` is a folder of yours. The step `plan` needs about 25 GB of memory and ten
minutes, because it reads the lists of the whole proof. The last one prints how many files Lean accepted and how they
compare with ours; `OUT/RESULT.tsv` has one line a file with its time and memory.

What Lean accepts is proved, whoever made the file, as long as its text does not switch the kernel's check off and
uses neither `sorry` nor an axiom of its own nor a calculation by compiled code (`native_decide`). Lean lets such
texts pass; `rebuild.py` looks for them in every file that is not ours to the last constant. The comparison only says
whether it is the file that we checked.

Lean can also take a file without its theorem. Some commands start a search program while Lean compiles the file, and
where the search leaves a part open, they only write `PART .. OPEN` and leave its theorem out. Where the comparison
alone would say `ACCEPTED` and the file lacks a theorem of that name that our file has, `rebuild.py` says `NO THEOREM`:
the file is not counted as accepted, the next call of `build` asks it again, and a file above it that Lean then refuses
is `LEFT OUT`. Where a search program has several forms and `program/starters/FORMS_BY_FILE.tsv.zst` of its folder
names the one with which our file was made, `build` gives Lean that form, and if the file comes out without its
theorem, once more the starter under its own name; the page of
[`cell-40-boxes-and-planners`](families/cell-40-boxes-and-planners) says how the forms are laid.

`fetch` takes files that are too large for this repository from the releases
[`texts-v1`](https://github.com/tejasvi/smale6-six-bodies/releases/tag/texts-v1),
[`texts-v2`](https://github.com/tejasvi/smale6-six-bodies/releases/tag/texts-v2),
[`short-files-v1`](https://github.com/tejasvi/smale6-six-bodies/releases/tag/short-files-v1) and
[`tables-v1`](https://github.com/tejasvi/smale6-six-bodies/releases/tag/tables-v1), or from Zenodo where they lie
there. `packs.tsv` names each of them with its size, its SHA-256 sum and its places, and a file with another sum is
refused. You can also download them by hand: `files.*`, `imports.*` and `compare.*` into `LISTS`;
`library.index.tsv.zst` into a new folder `library` and `texts.index.tsv.zst` into a new folder `texts`, both beside
this page; each pack of `OUT/PACKS.tsv` into the one of these two folders that the list names with it; `tables.*.tar`
is unpacked beside this page. If you unpack all packs of texts into one folder, unpack those whose names begin with
`library-corrections` last: a few texts stand in two packs, and these are the right ones. Some 70,000 texts read a
file of numbers while Lean compiles them, and `rebuild.py` lays these files beside the texts. If you compile such a
text by hand, let `make.sh` of its folder write it, or unpack `data-files.tar.zst`, `data-files-2.tar.zst` and the
packs whose names end in `.data-files.tar.zst` into the folder that holds the texts; start Lean in that folder.
`DATA.tsv` in the folder of a family says which of its files lie outside of this repository, and where.

## Everything

The list of imports gives the order: a file can be compiled as soon as the files that it imports are there. The
longest chain has 1,131 files. To compile all files would take about 7.8 million vCPU-hours, estimated from 1,000
files drawn at random (standard error 12 percent). For 961 of these files the check by the kernel was also timed by
itself, and it took 92 percent of their time. Writing the texts takes additional time that we have not measured for
all files. The compiled files take 127 TB. In a random sample of 2,000 files half had at most 263 files below them, 77
percent at most 5,000, and all but two fewer than 20,000; the two largest had 22,351 and 33,457.

Lean loads all files below the one that it compiles. For the files near the top this is more than the memory of a
usual machine can hold, for the main theorem several terabytes. Five files of the library need some 80 GB each:
`BTLW.CopyV1`, `BTLW.RowV1`, `BTRA.BlkKillV2`, `BTRA.GMemV3` and `BTRA.MemB23V6`. We compiled the main theorem over
copies of the files that it imports, in which only the list of imports is shortened.
[`checks/last-theorem-tools`](checks/last-theorem-tools) has the program that writes such copies and compares every
constant with the original.

## What comes out the same, and what does not

* **The same text.** A program of the kind `program` writes our text again, byte for byte. `compare.*.tsv.zst` has the
  SHA-256 sum of the text of every file. For some programs the last digits depend on the processor, on the version of
  Python or numpy, or on the C library; their `README.md` says what gives our bytes, and what comes out elsewhere. If
  the package gmpy2 is installed, mpmath uses it by itself, and in rare cases a last digit is then another one: set
  `MPMATH_NOGMPY=1` in the environment, except where the page of a folder names gmpy2 among the things it needs. Some
  programs search with a limit in seconds; on a slow or very busy machine such a search can end before it is through,
  and the text then comes out otherwise or not at all: write it once more with fewer calls side by side. A text with
  other last digits can be compiled like ours, and Lean decides whether its proof holds. A program may not run on your
  machine, or may give other last digits there. For about 36 million of these files the text lies in a pack as well,
  among them the files of programs that were not run over all their files (`texts-beside-the-programs`): `python3
  rebuild.py plan OUT --packs --lists LISTS`, then `fetch OUT` and `texts OUT`, takes from there what is still missing
  or has another sum. For about 21 million of them the text in the pack has another comment than the one that the
  program writes; its sum is then not the one in the list, and the rest of the text is the same.
* **Other numbers, the same statement.** A program of the kind `search` looks for the numbers of a box anew. The file
  has the same name and proves the same statement, but the numbers in its proof can be others. Such a program is given
  only for files of which nothing but the theorem is used elsewhere. In rare cases such a search ends without data. We
  ran all 112,043 searches once, in a shorter form that uses only their last step, and 832 of them ended in this way;
  the release contains our texts of the 23,546 files that belong to them. `python3 rebuild.py plan OUT --packs --lists
  LISTS`, then `fetch OUT` and `texts OUT`, takes them from the packs. More time was enough for the two that we tried
  again; the page of the folder `tubes-round-one-zero` says how to give it. For some families the program makes all
  files of a box anew. Then the files inside of the box can be others, and only the theorem of the box that the rest
  of the proof uses is the same; `MAP.tsv` calls this `box`.
* **The same compiled file.** Compiled on another machine, most files come out with the same bytes as ours. The sum in
  the list `files.*.tsv.zst` is that of the layout in which we keep a file; [`checks/stored-form`](checks/stored-form)
  brings a compiled file into this layout. `rebuild.py` says for each file how far it agrees with ours: `FILE` (the
  same bytes as Lean wrote for us), `STORED` (the same bytes in the layout in which we keep it), `CONTENT` (every
  definition, statement and proof is the same) or `STATEMENTS` (the same theorems and axioms as ours, with the same
  definitions where a statement of the file names them; its proofs and its other definitions can differ).
* **Options.** Some files were compiled with options that do not stand in their texts. `MAP.tsv` gives them. With
  other options the definitions and statements of a text are the same, but some bytes can differ, and so can the
  numbers in the names of helpers that Lean makes (`f.match_3`). A few files name such helpers of files below them;
  Lean refuses these files when the files below were compiled with the other setting of `Elab.async`. The options in
  `MAP.tsv` are the ones with which everything fits together. `module=NAME` means that the file was compiled under
  another module name. Some files of the oldest part of the library were compiled under a longer module name that is
  not given here; Lean builds its first word into the names of a few instances, so these files, and files that name
  such an instance, come out as `STATEMENTS` or are only accepted. So do a few newer files, of cell 40 for instance, in
  which only the height of some definitions is one more than in ours.
* **Four empty files.** 202,713 texts of the packages `NPKHL`, `NPKH2` and `NPKHR`, most of them `NPKHL.cfr1.*`, make
  helper constants whose names hold a hash over all fast forms registered in the modules below. To get exactly the
  constants of the proof, compile the texts of these three packages with four modules below that they do not use as
  empty files: `FEJ.FastJ1`, `FEJ.FastK1`, `RCEP.FastP1`, `RCEP.FastQ1` (an empty file is what Lean writes for the
  text `prelude` alone); for their other texts it changes nothing. With all four as they are, the texts compile as
  well and prove the same theorems, but many of the 202,713 make helper constants more under other names (29 of the 52
  that were tried, each of them 530 to 1,174 more), and the texts `NPKHL.cfr1.*` need 20 GB instead of 3.
* **A program that Lean starts.** Three texts of the library, `K40C6.mm8_255_57_99_s1`, `K40C6.mm8_255_57_99_s2` and
  `K40C6.mm8_255_57_99_s4`, start a planner of cell 40 while Lean reads them, and stop with a message when it is not
  there. The folder [`cell-40-boxes-and-planners`](families/cell-40-boxes-and-planners) builds it and says where to
  put it.
* **Warnings.** A warning of one of Lean's linters is stored in the compiled file, together with the path under which
  Lean was given the text. Such a file hardly ever has our sum, and `rebuild.py` says `CONTENT`.
  [`checks/stored-warnings`](checks/stored-warnings) names the lines of the map where this was seen: 275 lines, in
  which 7.3 million files stand. It is a lower bound. A notice that a name is deprecated is not stored.
* **Comments.** In the released texts, comments that spoke of our machines or of the course of the work were taken out
  or shortened; the number of lines is the same, and the code was not touched, except that in a small part of the
  texts the path of a data file that Lean reads is another one, with the same numbers in the file. Lean drops a plain
  comment, and then the compiled file is the same as ours. It keeps the words of a comment that begins with `/--` or
  `/-!`; where such a comment was changed, in a few million files, the compiled file has other bytes, and `rebuild.py`
  says `CONTENT`. Short names that are left at the head of a file are names of programs that wrote it.

## The families

Every folder in `families` has a `README.md` and its lines of the map in `MAP.tsv`. Where a page and `MAP.tsv` name
different numbers of files, `MAP.tsv` counts: a text that two folders can give is counted once. The last field of
`MAP.tsv` describes a family in one sentence, written from some of its files; `TEXT_KINDS.tsv.zst` says for every
family of texts, counted over all of them, how their closing theorems begin. The folder of a family whose files come
as texts often holds nothing else but a few lists of names. The list `texts.list` and other long lists of names that
its page mentions are not repeated here: `texts.index.tsv.zst` says for every name in which pack its text lies, and
`compare.*.tsv.zst` has the SHA-256 sum of every text. Some packs were joined or got another name after the pages were
written: where a page names a pack of texts, or counts them, the index is right. In some packs a few more comments
were made neutral after the page of their folder was written. Of the 62.2 million texts in the packs 37.1 million are
the sources that were compared with the compiled files (`VERIFICATION.md`), byte for byte. In the other 25.1 million a
comment was changed for the release or, in 4,257 of them, the place of a data file that the code names; and where a
source was a wrong copy, the right text stands. This was followed for every one of them, by the checksums before and
after the change or by comparing the code of both texts. The lists `compare.01` to `compare.16` give the sum of every
text as it goes out; they are "the table beside the packs" of the folder pages, and where a page or a folder's own
table says something else about a text, they are right. A folder with a program has it in `program`, its tables in
`data`, up to three files as `samples`, and `make.sh`, which is called in one way everywhere:

```
bash make.sh NAME OUT        # writes the Lean text of the module NAME to OUT/<its path>.lean
```

Go into the folder first, because some of the programs look for their files where you stand, and give `OUT` as a full
path (lists of names too). For many files of one folder there is a faster way, because the tables are read once: `bash
make_many.sh NAMES OUT JOBS` where the folder has that script (`NAMES` is a file with one name a line), else the
command that `MANY.tsv` gives for the folder. `rebuild.py` uses both by itself.

When a program says that a text came out with another sum and then does not end, stop it: the other texts are written.
Start no more processes than the memory allows: when the system ends one of them, a call that shares its work among
several can wait for ever. `rebuild.py` ends a call that stands still for 30 minutes and counts it as a fault; `--idle
MINUTES` sets another time.

[`WORDS.md`](WORDS.md) says what the words on these pages mean, each with the name of its definition in Lean; where a
page and a definition differ, the definition counts.

The larger tables are attached to the release
[`tables-v1`](https://github.com/tejasvi/smale6-six-bodies/releases/tag/tables-v1); `DATA.tsv` in the folder names
them with their sums and with the file of the release that holds them. The families that come as texts are in 1,231
packs (1,231.4 GB) attached to the releases
[`texts-v1`](https://github.com/tejasvi/smale6-six-bodies/releases/tag/texts-v1),
[`texts-v2`](https://github.com/tejasvi/smale6-six-bodies/releases/tag/texts-v2) and
[`short-files-v1`](https://github.com/tejasvi/smale6-six-bodies/releases/tag/short-files-v1). `texts.index.tsv.zst`
says for every name in which pack its text lies, and `packs.tsv` has the size and the SHA-256 sum of every pack.

## The 16,410 assembled files

A program assembled these files from compiled files, with every definition, statement and proof unchanged.
[`assembled`](assembled) (some pages of families call this folder `assembled-files`) has the program and, for each of
the 16,410, the names of its parts in their order, 5,089,217 files in all. What is said above about texts and programs
holds for the parts too; their lines of the map are in `MAP_PARTS.tsv`. `rebuild.py` makes the parts first and then
puts the file together.

## The programs that check

| folder | question |
|---|---|
| [`checks/content-sums`](checks/content-sums) | two sums of a compiled file: over the content of all its constants, and over the names and statements of its theorems |
| [`checks/homes-circles-axioms`](checks/homes-circles-axioms) | does every constant that a file uses stand in it or below it; does any file stand below itself; which axioms are declared or used |
| [`checks/kernel-over-compiled-files`](checks/kernel-over-compiled-files) | lets the kernel of Lean go over compiled files, with or without the closed calculations |
| [`checks/last-theorem-tools`](checks/last-theorem-tools) | finds what lies below a file, and writes copies of files in which only the list of imports is shortened |
| [`checks/library-through-lean`](checks/library-through-lean) | what Lean answered when the texts of the library were compiled again as they are released, one line for each text |
| [`checks/slices-for-nanoda`](checks/slices-for-nanoda) | writes the declarations of a compiled file in the form that nanoda reads |
| [`checks/stored-form`](checks/stored-form) | brings a compiled file into the layout in which we keep it, so that its sum can be compared |
| [`checks/stored-warnings`](checks/stored-warnings) | which lines of the map have files in which Lean stored a warning, so that their bytes nearly always differ from ours |
| [`checks/whole-environment-load`](checks/whole-environment-load) | loads a file with everything below it into one environment and gives every constant of it, and of further files that are named, to the kernel of Lean |

## Licences

Some program files hold or follow code of others; [`THIRD_PARTY/THIRD_PARTY.md`](THIRD_PARTY/THIRD_PARTY.md) names
every one of them with its licence and its source. The licence texts lie in
[`THIRD_PARTY/licences`](THIRD_PARTY/licences).
