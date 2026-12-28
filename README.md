# Six bodies in the plane: finitely many central configurations for all positive masses

Lean 4 files for the paper "Finiteness of central configurations of six bodies in the plane for all positive masses"
by Tejasvi Singh Tomar (ORCID [0000-0003-4668-3639](https://orcid.org/0000-0003-4668-3639)).

* Paper: <https://doi.org/10.5281/zenodo.25666398> (version 1; all versions:
  <https://doi.org/10.5281/zenodo.25666397>)
* Software and data: <https://doi.org/10.5281/zenodo.25725906> (version 1.2: this repository as one archive, and the
  lists of all files of the proof; version 1.1: <https://doi.org/10.5281/zenodo.25707532>; version 1:
  <https://doi.org/10.5281/zenodo.25666396>)

**Status.** Preprint, December 28, 2026. The proof is formalized in Lean and was checked by computer, as described
[below](#how-the-proof-was-checked). Please report errors in the
[issues](https://github.com/tejasvi/smale6-six-bodies/issues) of the repository.

## The result

A *central configuration* is a position of bodies in which gravity accelerates every body straight toward the common
center of mass, in proportion to its distance from it. With suitable velocities such a figure turns like a rigid body.
Smale's sixth problem asks whether, for every choice of positive masses, there are only finitely many central
configurations in the plane, if figures that differ by translation, rotation, change of scale or reflection count as
one. The paper proves this for six bodies.

The formal proof gives no bound and no list. It says nothing about bodies in space, or about masses that are zero or
negative.

**What was known.** Hampton and Moeckel proved finiteness for four bodies (2006), Albouy and Kaloshin for five bodies
and all masses outside an exceptional algebraic set (2012). For five bodies and all positive masses there are several
preprints of 2026, by the author ([arXiv:2610.13100](https://arxiv.org/abs/2610.13100)), by Chen and Tong
([arXiv:2610.16107](https://arxiv.org/abs/2610.16107)), by Liu and Liu
([arXiv:2610.28168](https://arxiv.org/abs/2610.28168)) and by Wu ([Hexagon
2610.00467](https://hexagonmath.org/2610.00467v2)). For six bodies Chang and Chen reduced the question to 117 diagrams
and excluded 32 of them for all positive masses ([arXiv:2303.02853](https://arxiv.org/abs/2303.02853); 31 directly,
and one because its relation between the masses has no positive solution). Two preprints of October 2026 prove
finiteness outside an exceptional algebraic set of masses (generic finiteness), one by Chen and Tong
([arXiv:2610.23329](https://arxiv.org/abs/2610.23329)), who announce a second part on the exceptional masses, and one
by the author ([doi:10.5281/zenodo.23720035](https://doi.org/10.5281/zenodo.23720035)). Later preprints give generic
finiteness for every number of bodies, by Aquino-Michaels
([doi:10.5281/zenodo.24371245](https://doi.org/10.5281/zenodo.24371245)), by Chandler
([doi:10.5281/zenodo.24700014](https://doi.org/10.5281/zenodo.24700014)) and by Liu and Liu
([arXiv:2612.21783](https://arxiv.org/abs/2612.21783)). A recent preprint by Dr.Jo treats the masses (1, 1, 1, 1, 1,
mu) for every mu > 0 ([doi:10.5281/zenodo.25166170](https://doi.org/10.5281/zenodo.25166170)). The introduction of the
paper says more. The author knows of no earlier proof for six bodies and all positive masses.

**The idea.** If some masses had infinitely many central configurations, the equations, read over the complex numbers,
would have a whole curve of solutions. Such a curve has an end at which distances tend to zero or to infinity while
the product of all distances does not tend to zero, and such an end belongs to one of the 91,273 *cells* of a list.
Most cells are impossible for all positive masses at leading order. The others survive there, most of them only for
special masses. They are excluded by the next orders of the equations, by the energy, by the symmetry under complex
conjugation or, in a few cases, because they cannot be the only ends of a curve. To do this for all masses, boxes
cover the space of the parameters (the masses, or shapes that determine the masses), and over each box all solutions
of the leading equations are enclosed, in exact arithmetic with whole numbers. This is the long part of the proof.

Most files of the proof were written by programs, one file for each box. Lean checks a file in the same way whoever
wrote it.

## The theorem in Lean

In Lean the theorem is `N6Final.AllMassesW4.mainTheorem6_all_masses : C133N6.MainTheorem6`. The statement stands in
[`statement/C133N6/StatementV1.lean`](statement/C133N6/StatementV1.lean):

```lean
/-- A planar configuration of `n` bodies. -/
abbrev Conf (n : ℕ) := Fin n → ℂ

/-- The bodies are at distinct points. -/
def CollisionFree {n : ℕ} (q : Conf n) : Prop := ∀ i j, i ≠ j → q i ≠ q j

/-- `q` is a central configuration for the masses `m`. -/
def IsCC {n : ℕ} (m : Fin n → ℝ) (q : Conf n) : Prop :=
  CollisionFree q ∧ ∃ (lam : ℝ) (c : ℂ), ∀ i,
    ((lam * m i : ℝ) : ℂ) * (q i - c) =
      ∑ j ∈ univ.erase i, ((m i * m j / ‖q i - q j‖ ^ 3 : ℝ) : ℂ) * (q i - q j)

/-- `q'` is the image of `q` under a similarity `z ↦ a z + b` (`a ≠ 0`), possibly composed with `z ↦ z̄`. -/
def Similar {n : ℕ} (q q' : Conf n) : Prop :=
  ∃ a b : ℂ, a ≠ 0 ∧ ((∀ i, q' i = a * q i + b) ∨ (∀ i, q' i = a * starRingEnd ℂ (q i) + b))

/-- Finitely many central configurations up to similarity. -/
def FinitelyManyCC {n : ℕ} (m : Fin n → ℝ) : Prop :=
  ∃ F : Finset (Conf n), ∀ q, IsCC m q → ∃ q' ∈ F, Similar q' q

/-- **The sentence of the main theorem**: for every positive mass vector, the planar six-body problem has finitely many central
configurations up to similarity (Smale's sixth problem for six bodies in the plane). -/
def MainTheorem6 : Prop := ∀ m : Fin 6 → ℝ, (∀ i, 0 < m i) → FinitelyManyCC m
```

It rests on the axioms `propext`, `Classical.choice` and `Quot.sound`, the three standard axioms of Lean, and on no
other.

## What you can check yourself

The proof reduces the theorem to a list of statements about the ends of such curves, the *residual list*. Most of this
list rests on statements with long computations. There are 39 of them, and the closing text of this release needs 23.
The 39 are numbered and are called *inputs* here. For six of them this repository holds the whole computation, over
Mathlib alone. Together they are two of the eighteen cases in Table 2 of the paper: input 32 is the line "88 (II)",
and the inputs 34, 36, 37, 38 and 39 together are the line "88 (III), X, Y kites". This part is the best place to
start, and input 32 is the shortest way to a whole case.

| folder | what Lean checks there | files | time |
|---|---|---|---|
| [`short-proofs/kites`](short-proofs) | the computation for the inputs 34, 36, 37, 38 and 39, from the definitions to the last number | 620 | 4.7 vCPU-hours |
| [`short-proofs/input32`](short-proofs) | the computation for input 32, in the same way | 404, one of them, `Input32All.lean`, written for this release | 1.5 vCPU-hours |
| [`statement`](statement) | the sentence of the theorem is the textbook sentence: central configurations, their classes, and relative equilibria in Smale's words | 3 | 22 seconds |

For the inputs 34, 37 and 38 the theorem proved there is the input itself. Input 32 is the conjunction of six cases,
and each of them is an instance of the theorem proved there. For the inputs 36 and 39 the folder proves the statement
about leading coefficients that carries the whole computation; the lemmas that lead from it to the input, which speaks
of curves, belong to the full proof and are not here. [`short-proofs/README.md`](short-proofs/README.md) gives the
details. The closing text of this release uses exactly these computations. In the full proof they stand over its own
definition files, from which the definitions here are copied.

Each folder is a Lake project. With Lean installed through [`elan`](https://github.com/leanprover/elan):

```
cd short-proofs/input32
lake exe cache get      # the compiled Mathlib
lake build
```

`lake exe cache get` downloads about 0.5 GB and fills 7.3 GB of disk space in the folder; all three folders use the
same Mathlib, so `.lake/packages` can be moved from one folder to the next. The compiled files of `kites` take 1.0 GB
more, those of `input32` 1.2 GB. For a single file Lean needs up to 11.4 GB of memory, a part of it for the files of
Mathlib, which all processes share. The times were measured on one machine; beside other work the same build took a
quarter longer. Lake compiles several files at the same time; [`short-proofs/README.md`](short-proofs/README.md) says
what to do if the memory is not enough. The last lines of the build print the theorems and their axioms.

## How the whole proof can be rebuilt

The full proof consists of 152,435,735 compiled Lean files, the closing text among them. The compiled files (127 TB)
are not part of this release. They are kept by the author for the time being; their names and SHA-256 sums are fixed
by the list in the Zenodo record, so that any file can be recognized later. The release holds what is needed to make
them again:

| files of the proof | how many | what is here |
|---|---|---|
| the library: definitions, general theorems, the files that join the parts, and some small families | 360,565 (0.2 percent) | the Lean texts, in 35 packs (23.2 GB; most of their names begin with `library`) in the Zenodo record https://doi.org/10.5281/zenodo.25680065 and at the release [`texts-v1`](https://github.com/tejasvi/smale6-six-bodies/releases/tag/texts-v1) |
| made by a program that writes the same texts again | 124,863,175 (81.9 percent) | the program and its tables, in `rebuild/families`; the larger tables are attached to the release [`tables-v1`](https://github.com/tejasvi/smale6-six-bodies/releases/tag/tables-v1) |
| made by a program that searches the numbers of a box anew | 201,280 (0.1 percent) | the program; the file has the same name and proves the same statement, the numbers in its proof can be others |
| made box by box by a program that searches the whole box anew | 452,685 (0.3 percent) | the program; the theorem of the box that the rest of the proof uses is the same, the files inside of the box can be others |
| given as texts | 26,541,620 (17.4 percent) | the Lean texts, in 1,231 packs (1,231.4 GB) attached to the releases [`texts-v1`](https://github.com/tejasvi/smale6-six-bodies/releases/tag/texts-v1), [`texts-v2`](https://github.com/tejasvi/smale6-six-bodies/releases/tag/texts-v2) and [`short-files-v1`](https://github.com/tejasvi/smale6-six-bodies/releases/tag/short-files-v1) of the repository |
| assembled from compiled files | 16,410 (less than 0.1 percent) | the program that assembles them and the names of their parts, 5,089,217 files, for which the same holds |

For the files of the third line the program searches the data anew. In rare cases such a search ends without data. We
ran all 112,043 searches once, in a shorter form that uses only their last step, and 832 of them ended in this way;
the release contains our texts of the 23,546 files that belong to them.

The folder [`rebuild`](rebuild) has the map of all families, the programs, and a page that says how to make any file
again together with everything below it: one command finds the files that are needed, one writes their texts, one
compiles them and compares the sums. All packs of texts, all tables and all lists together are 1,762 GB; one file with
everything below it needs only a small part of that: in a draw of forty files between 3 and 48 GB, half of them less
than 9 GB, beside the 19 GB of lists that are the same for every file. `rebuild.py` says how much before it fetches
anything. On the day of the release every pack of Lean texts and every large table is attached to the releases
[`texts-v1`](https://github.com/tejasvi/smale6-six-bodies/releases/tag/texts-v1),
[`texts-v2`](https://github.com/tejasvi/smale6-six-bodies/releases/tag/texts-v2),
[`short-files-v1`](https://github.com/tejasvi/smale6-six-bodies/releases/tag/short-files-v1) and
[`tables-v1`](https://github.com/tejasvi/smale6-six-bodies/releases/tag/tables-v1) of this repository. Zenodo holds
the paper (https://doi.org/10.5281/zenodo.25666398), this archive with the lists of all files
(https://doi.org/10.5281/zenodo.25725906), and in a further record (https://doi.org/10.5281/zenodo.25680065) the
library of Lean texts with the lists for comparing. In a random sample of 2,000 files half had at most 263 files below
them, and all but two fewer than 20,000. To compile all files would take about 7.8 million vCPU-hours, estimated from
1,000 files drawn at random (standard error 12 percent). For 961 of these files the check by the kernel was also timed
by itself, and it took 92 percent of their time. Writing the texts takes additional time that we have not measured for
all files. A much shorter form of the computations is in preparation.

## Where the parts are

[`files/README.md`](files/README.md) describes the list of these files and the list of their imports, and gives a
program that reads them. [`closing-text`](closing-text) holds the Lean text that puts the proof together,
[`inputs`](inputs) the statements of the 39 inputs, and [`other-fields`](other-fields) the statements of the residual
list that do not rest on the statement of an input (for the diagrams 7, 11, 47, 98, 102 and 117 and for parts of 29,
66 and 94). The proofs of the 23 inputs that are needed and of these fields, the tables of the cells, further theorems
that some fields need besides the inputs, and the lemmas that join everything, some of them with computations of their
own, are part of the full proof.

## How the proof was checked

Lean's kernel accepted all but 16,410 of the 152,435,735 files when they were compiled or later, for most of them
according to the record of that run; the 16,410 were assembled by a program from about five million accepted files. By
December 26, 2026, a second pass over the files of the published list had repeated every step of logic, but not all
numerical calculations, and had refused none. A random sample of 16,788 files was repeated in full, and none was
refused.

All checks were made with the author's own programs, apart from Lean and nanoda. The short proofs and the statement
can be checked with Lean and Mathlib alone. [`VERIFICATION.md`](VERIFICATION.md) says in detail what was checked, how,
and what was not.

## Folders

| folder | contents |
|---|---|
| [`short-proofs`](short-proofs) | the computations for the inputs 32, 34, 36, 37, 38 and 39, with notes that lead from the mathematics to the Lean names |
| [`statement`](statement) | the statement of the theorem, and the proof that it is the textbook statement |
| [`inputs`](inputs) | the printed statements of the 39 inputs with every definition, and `INDEX.tsv` |
| [`other-fields`](other-fields) | the printed statements of the other fields of the residual list, and the full systems of equations for three places of the paper |
| [`closing-text`](closing-text) | the last Lean text of the proof, `MainAllMassesW4.lean`, and the theorem in textbook words, `SixBodiesW4.lean` |
| [`files`](files) | description of the lists of all files, and the program `lists.cpp` |
| [`cells`](cells) | the list of the 91,273 cells of Section 3 of the paper, with the short reason for the 70,652 that have one and the reason of Section 4 for 5,792 others, and a program that counts the numbers of the paper |
| [`dictionary`](dictionary) | the class numbers of the files, the diagram numbers of Chang and Chen, and a program that compares them |

[`FORMALIZATION.md`](FORMALIZATION.md) leads from the statements of the paper to the Lean names. `SHA256SUMS` covers
every file.

## Words

* *Lean* is a proof assistant, *Mathlib* its library of mathematics, `elan` its installer and `lake` its build tool.
* The *kernel* is the small part of Lean that checks every single step of a proof. A *compiled file* (`.olean`) is
  what Lean writes when it has accepted a source file: all definitions, statements and proofs in full detail.
* `decide +kernel` lets the kernel carry out a computation, for instance with whole numbers. `native_decide` would
  trust compiled code instead; it does not occur here. `rfl` proves that two things are equal by definition. `sorry`
  would mark a gap; it does not occur either.
* *nanoda* is a second proof checker for Lean, written in Rust independently of Lean's kernel.
* A *vCPU-hour* is one hour of one virtual processor, that is, of one hardware thread.
* The *diagrams* are those of Albouy and Kaloshin: they show which forces between the bodies and which positions have
  the lowest order at an end. A *class* is a diagram up to the names of the bodies and the exchange of the two colors;
  [`dictionary/README.md`](dictionary/README.md) explains both, and the cells.

## Versions

Lean 4.35.0 (commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc) and Mathlib at commit
56a005855ea17e0b0958f73ec801ae140b0a1679.

## Corrections

**Version 1.2 (December 29, 2026).** No statement, no proof, no Lean text, no pack and no sum of a compiled file has
changed against version 1.1. Two scripts, one table and sentences of some pages were corrected; two tables and one
small script are new:

`rebuild.py` said `ACCEPTED` for a file that had come out without a theorem that our file has. That can happen in
107,400 files of `rebuild/families/cell-40-boxes-and-planners`: a command with `chart_box` in its name starts a search
program while Lean compiles the file, and if the search leaves a part open, Lean reports no fault. The files that use
the theorem were then refused. `rebuild.py` now says `NO THEOREM` for such a file, does not count it as accepted, and
makes it again when it is called once more; a file above it that Lean then refuses is called `LEFT OUT`. When a file
is made again, the accepted files above it are asked again, too.

`put_planners.sh` in that folder laid only one form of each small script that starts a search program, the form that
had been used for most files. But 13,444 files of the proof had been made with another form, and with the form that
was laid their search can stay open. (The notes of version 1.1 count 12,360 such cases. 1,285 more, files with the
command `chart_box2`, were missing in the last column of the table `program/starters/STARTERS.tsv`, which now has
them; 201 files have two such cases.) The script now lays all forms of the 14 starters `chart..` that have several,
with their programs. The new table `program/starters/FORMS_BY_FILE.tsv.zst` names the form for 107,364 of the 107,400
files, the other 36 have only one, and `rebuild.py` uses it. Under its own name each of the 14 calls its forms one
after the other until one closes the search. A text can also ask for a box whose search stayed open in our own run.
The new table `program/starters/OPEN_IN_OURS.tsv.zst` names these boxes, 17,374 in 11,615 files; nothing in the proof
takes their theorems from these files, and they do not make a file `NO THEOREM`. As a test 172 files of this folder
that start a search were made again in this way, and 166 of them came out byte for byte as ours. The other six give
the files above them the same theorems with the same statements: in four the search found another plan, so that the
helper theorems inside the file are others, and two hold in addition theorems of boxes that stayed open in ours.

`rebuild.py build` waited without an end when a file imports a file that is neither in the plan nor accepted. It now
leaves such a file out and names the import.

Three pages said too much or too little about the sums of the content. `rebuild/checks/content-sums/CHECK.md` said
that a file for which neither sum is ours is another text or a wrong one. It can also be the right text: when our file
was compiled over another build of a file below it, in which a definition had another height, the number by which Lean
orders the unfolding of definitions, both sums can differ although every statement, definition and proof is the same.
`rebuild/README.md` and the help of `rebuild.py` said that a file with the word `STATEMENTS` has the same definitions
as ours. It states the same theorems and axioms, with the same definitions where one of these statements names them;
its proofs and its other definitions can differ. `rebuild/checks/library-through-lean/README.md` now names the height
of a definition among the things that the comparison there does not look at, and says what the column `statements` of
its table means.

`rebuild/README.md` and `rebuild/checks/stored-warnings/README.md` also said that a compiled file in which Lean stored
a warning never has our sum; a few have it.

`VERIFICATION.md` said of 64 texts that 56 gave the same content, that one was not through, and that `HGM40Q.x1_00275`
gave no theorem. The first of these two is through now, and the second was compiled with the form of its starter with
which our file was made; both came out byte for byte as ours, so it is 58. It also gave older counts of nanoda; it now
gives those of December 28, which stand in the second version of the paper, too, and says what nanoda has read at the
top of the proof.

`VERIFICATION.md`, `closing-text/README.md` and `rebuild/checks/homes-circles-axioms/README.txt` said that no file uses
an axiom other than `propext`, `Classical.choice` and `Quot.sound`. No theorem rests on another one, but one file,
`K40RN.CntV3`, holds an unsafe counter, `K40RN.V3.tickU`, that rests on `lcProof`, an axiom of Lean's own compiler; no
theorem can use it. The three pages now say so, and also why 314 theorems and definitions in 29 files can look like
axioms. The first two pages now also say which of these questions were asked file by file and which in one load of all
files.

**Version 1.1 (December 28, 2026).** No statement, no proof, no Lean text, no table, no pack and no sum of a compiled
file has changed against version 1. Corrected were scripts with which files are made again or checked, and sentences
that said too much:

One line of the script [`rebuild/assembled/make.sh`](rebuild/assembled/make.sh), which puts an assembled file together
from its compiled parts, was wrong in version 1. The script looked for the name of the file anywhere in its table. For
941 of the 16,410 assembled files the name also stands in an earlier line of the table, the line of another file, as
the last of its imports, and the script took that line. The file that it wrote held the right declarations, but it had
the stored name and the imports of the other file, and so it did not have the published sum. The script now takes the
line that begins with the name. The 941 names, which all begin with `X12HR`, are in
[`names_corrected_in_v1.1.txt`](rebuild/assembled/names_corrected_in_v1.1.txt) beside the script. With the corrected
script all 941 files and 300 files drawn at random from the 16,410 were put together again from their compiled parts;
all of them have the published sum. If you use version 1, replace this script. Files of this list that you made with
version 1 have to be made again, in a new folder `OUT` or after you have taken their lines out of `OUT/RESULT.tsv`,
because `rebuild.py build` does not make a file again that it has already counted as accepted.

A second script, `rebuild/checks/whole-environment-load/program/table.sh`, writes the list of compiled files that one
of the checks reads. When a folder named to it was missing, it left out this folder and all folders after it, and
still ended with exit code 0. The check then fails, because files have no line in the list, so no wrong file could
pass. The script now stops with an error.

The program `slices_through_nanoda.py` in `rebuild/checks/slices-for-nanoda` wrote `REFUSED` for a module whose slice
had no answer in the time that it was given, when a shortened form of the slice was rejected; that says nothing about
the module. It now writes `NO ANSWER`, and so it does for a slice beyond a limit of nanoda itself. It also no longer
asks a module that nanoda refused with every definition in full once more in the shortened form, whose yes version 1
wrote as `thin`; in the runs for the paper that did not happen.

The page `rebuild/checks/last-theorem-tools/CHECK.md` said that a text compiled with `compile_light.sh` always gives
the same bytes as over all files below it. That holds only when Lean gives no warning, because Lean stores a warning
together with the path of the text. The closing text has two such warnings, so a file that you compile yourself under
another path has another sum than the published one. The pages now say so.

`VERIFICATION.md` said that the texts outside of the library that were compiled again "come from every folder that
gives texts but one". They come from at least 826 of the 873 folders, and their number is now 28,653. The page of
`rebuild/checks/library-through-lean` said that these texts and those of the library were compared "term by term". The
program looks at a little less; the page now says at what.

The first version of the paper says of the texts (page 50) that, but for comments and the paths of data files, they
are as they were. We know of one text of which this is not true: the compiled file of `CPZS.CPLQ00000` was made from
another version of it. In the published text the proof of one theorem, `CPZS.CPLQ00000.R001.side`, has other numbers.
Lean accepts this text, and it gives the same statements.

The first version of the paper says of the texts of files that belong to no family (page 51): "For 327,198 of them
every definition, statement and proof is the same as ours." This sentence rests on the same comparison and has to be
read in this way. As a test 3,000 of the 327,198 were drawn at random, compiled again and compared by the sum CONTENT
of the release, which counts every constant with its statement and its definition or proof, down to bound variables,
universe levels and binders, and reads helpers that Lean numbers itself, and names of the same form, by their content.
2,998 of them had the same sum, none had another one, and two were not compiled again to the end.

`rebuild/README.md` said that on an Intel processor with AVX-512 490 of the 496 folders that we tried gave the
published bytes for every file, and six gave some files with other last digits. Files of 32 of these folders were not
through at that time. With more time it is 487 folders, and eight with other last digits. In one a file was not
through.

The script `rebuild/families/cell-40-boxes-and-planners/program/put_planners.sh`, which builds the search programs
that Lean starts while it compiles the texts of that folder, did not take the relative path that `rebuild.py` printed,
and did not say that some of its sources have to be fetched first. It now makes the path full, names the command that
brings them, and copies anew a work folder that an earlier call left incomplete. The line that `rebuild.py` prints now
has full paths and, where tables of that folder are missing, begins with that command.

Some smaller sentences were corrected as well: `CHECK.md` counts seven programs, not six, and gives the time of Lean
apart from that of the links before it; `rebuild/assembled/README.md` says which imports `check.lean` compares; the
line that `rebuild.py` prints for texts that cannot be made on the reader's machine names AVX2, a compiler or a
package, and other last digits as reasons too, not AVX-512 alone; `VERIFICATION.md` gives 4,547 in place of 4,545.

The files of the published list were not made with `make.sh`. The help text of `rebuild.py` now gives the right size
of the lists, 19 GB in place of 16.

## Citation

```
@misc{Tomar2026SixBodiesAllMasses,
  author = {Tomar, Tejasvi Singh},
  title  = {Finiteness of central configurations of six bodies in the plane for all positive masses},
  year   = {2026},
  doi    = {10.5281/zenodo.25666398},
  note   = {Preprint}
}
```

## Licences

Lean files and programs: Apache License 2.0 ([`LICENSE`](LICENSE)). Texts, printed statements and lists: Creative
Commons Attribution 4.0 International ([`LICENSE-CC-BY-4.0.txt`](LICENSE-CC-BY-4.0.txt)). Some program files below
`rebuild/` hold or follow code of others (OpenBLAS, LAPACK, NumPy, pocketfft and mpmath under BSD licences, the GNU C
Library under the LGPL, version 2.1 or later, CPython under the PSF licence, Arm Optimized Routines under the MIT
licence); [`rebuild/THIRD_PARTY/THIRD_PARTY.md`](rebuild/THIRD_PARTY/THIRD_PARTY.md) names every one of them with its
licence and its source.
