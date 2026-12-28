# How the proof was checked, and what was not done

## The checks

All but 16,410 of the 152,435,735 compiled files were accepted by Lean's kernel, with all their calculations, when
they were compiled or in a later run. These 16,410 files were assembled by a program from about five million compiled
files that the kernel had accepted, with every definition, statement and proof unchanged. For each of the other
152,419,325 files one of three things has been shown. For 81,419,383 files the command with which Lean was called was
read, or the programs that may have called it, as they were kept. For 48,429,746 files the command was not looked up
one by one, but the scripts, commands and logs that were kept where they were compiled were searched. Neither way
showed a case in which one of these files was compiled with the option that turns the kernel's check off. The other
22,570,196 files were checked again by the kernel with all their calculations, the last of them on December 27, 2026,
and none was refused. One of these three things has also been shown for each of the 5,089,217 files from which the
16,410 assembled files were made. By December 26, 2026, the kernel had gone once more, file by file, over every step
of logic in all files of the published list, and had refused none. For the 1,505 files that were made last this pass
included every calculation. For the other 152,434,230 it takes closed calculations, that is, equations between
finished numerical terms, 11,641,284,761 in all, as stated; they were carried out by the kernel in the first check of
each file (for the 16,410 assembled files, in the check of the files that they were assembled from) and have not all
been carried out again. A random sample of 16,788 of these files was checked again, also with all calculations, and
none was refused. If one file in 5,600 were refused, such a sample would have met one with a probability of 95
percent; it tests the records and is not a proof. The proof is complete if two things are true that rest on the author
and not on Lean: that the calculations, which the second pass took as stated, were carried out as the records of the
first runs say, and that the files fit together, as the programs of the author found.

nanoda, a proof checker written independently of Lean's, has checked a part of the files. It takes as given the
theorems that a file takes from others. It accepted with all calculations the 1,505 files that were made last, the one
with the final theorem among them; 54,650 others; and 3,179,028 files that contain no closed calculation, so that
nothing in them was taken as stated. By December 28, 2026, it had also accepted the logic of 64,758,763 further files,
with their closed calculations taken as stated, 1,681,597 of them with the large definitions of other files given by
their types only. It refused none that it got with every definition written out. For 15,403 files it settled nothing:
it ran out of time or memory, met a limit of its own, was stopped with its batch, or got only a shortened file, with
definitions left out. For 12,433 of them it rejected such a shortened file. A missing definition can make it reject a
right file, but not accept a wrong one. 402 were too large to be written for it, and the other 84,423,475 files were
not given to it. A second random sample, of 2,509 files drawn from all files but the 1,505 last ones and not counted
above, was given to nanoda with all calculations: it accepted 2,508, refused none, and gave no answer on one, for
which it ran out of memory. Counted strictly, the file without an answer as one that fails, this says with 95 percent
confidence that fewer than one file in 529 would fail.

nanoda has also read the top of the proof, from the final theorem down: 44,489 theorems, which derive the final
theorem from 61,404 statements that are proved in 10,426 files further down, and from 4,546 statements of Mathlib. It
accepted all of these theorems and refused a wrong one that had been planted. The 61,404 statements themselves are not
covered by this: for them there is Lean's kernel in every file, and nanoda, with all calculations, in 10,397 of the
10,426 files by December 28, 2026; these hold 61,374 of the statements. The rest of the proof lies below these files.

For the final theorem Lean printed the axioms `propext`, `Classical.choice` and `Quot.sound`; it had then loaded only
a part of the files below it (202,019 of them, 41 as copies in which only the list of imports is shortened). Programs
of the author settled the question for all files. Reading them one by one, they found that no file declares an axiom,
that no theorem rests on another axiom than these three, and that each name that a file uses is declared in that file
or in a file below it. In one load of all files, which does not compute their proofs again, they found that no name
stands for two different statements and that each file comes after all files that it imports; so no reference is
circular. Two things can look otherwise. One file, `K40RN.CntV3`, holds an unsafe counter, `K40RN.V3.tickU`, that
rests on `lcProof`, an axiom of Lean's own compiler; Lean's kernel lets no theorem use an unsafe constant. And 29
files in Lean's module system show 314 theorems and definitions as axioms, because their proofs and values stand in a
second file beside them; the page in `rebuild/checks/homes-circles-axioms` says more. A program of the author loaded
all files into one memory; over them Lean's kernel accepted once more the final theorem and the 1,505 files that were
made last. Lean's own import has never been run over all files at once.

The 1,505 files that were made last are the computations of `short-proofs` over the definition files of the full
proof, a part of the computation of input 6 without its four conditions that Y_1, Y_2, Y_3 and Y_4 are not 0, the
lemmas that join them to the rest, and the closing text.

All checks were made with the author's own programs, apart from Lean and nanoda. Programs that put the same questions
to any set of compiled files are in [`rebuild/checks`](rebuild/checks), with small examples in which they have to find
a fault. [`files/lists.cpp`](files/lists.cpp) checks on the lists alone that every import is in the list or belongs to
Lean or Mathlib, and that no chain of imports closes.

## What this means for a reader

* **The statement.** Whether the theorem says what the paper claims does not depend on any of these runs.
  [`statement`](statement) holds the sentence with every definition over Mathlib alone, and a proof that it is the
  textbook sentence. The sentence and its definitions can be read in a few minutes, and Lean checks them in seconds.
* **Six of the 39 inputs.** [`short-proofs`](short-proofs) holds the computations for the inputs 32, 34, 36, 37, 38
  and 39. Together they are two of the eighteen cases in Table 2 of the paper: input 32 is the line "88 (II)", and the
  inputs 34, 36, 37, 38 and 39 together are the line "88 (III), X, Y kites". Anybody with Lean and Mathlib can check
  them whole. For the inputs 36 and 39 the lemmas that lead from the computation to the input belong to the full proof
  and are not in that folder.
* **The rest of the residual list.** The statements of the other inputs and of the other fields of the list are in
  [`inputs`](inputs) and [`other-fields`](other-fields), printed by Lean out of the compiled files. The proofs of
  these fields and of those inputs that are needed are part of the full proof.
* **The full proof.** The compiled files (127 TB) are not part of this release. They are kept by the author for the
  time being; their names and SHA-256 sums are fixed by the list in the Zenodo record, so that any file can be
  recognized later. A Lean source is kept for every file; for the 16,410 files that a program assembled from compiled
  files, these are the sources of their parts. Some of these sources read a data file or start a small planning
  program when Lean compiles them; those files and programs are kept as well. The sources were compared with the
  compiled files by the author's programs; most were not compiled again. Two random samples were drawn from an
  earlier, longer version of the proof; 4,015 of the drawn files belong to this list. The sources of 4,013 of them
  were compared with the compiled files, and every one fits; the other two are assembled files, which have no source
  of their own. If one source in 1,300 did not fit, such samples would have met one with a probability of more than 95
  percent. Since then every source of this list has been compared with its compiled file by a stricter form of the
  test. In the last 28.5 million, among them all that had not been compared before, 167 wrong sources were found and
  replaced; 816 differ from the compiled file only in a comment and 87 only in an import line that is not used. The
  test does not compile a source. So sources were also compiled again with Lean and compared with the files of the
  proof, constant by constant; `rebuild/checks/library-through-lean` says what this comparison looks at and what it
  does not. By it 327,198 of the 357,895 texts in the packs of the library gave the same constants again, 71 did not
  (that folder says for each of these why; where the text was wrong, the right one has taken its place). 28,653 texts
  outside of the library, 4,547 of them as the programs of this release write them, gave the same constants too. They
  come from at least 826 of the 873 folders of [`rebuild/families`](rebuild/families), among them 594 of the 596 whose
  program writes the texts. Some 370 more were tried at first without such an answer, most of them because a program
  that they start, memory or time was missing. The 64 among them whose answer had been a refusal or another content
  were compiled once more as this release has them, and none was refused. 58 gave the same content, among them
  `HGM40Q.x1_00275`, compiled with the form of its starter with which our file was made
  (`rebuild/families/cell-40-boxes-and-planners` names it), and three the same statements: `WQS.C4LowV1` and
  `CPZS.CPLQ00000` with another proof of one theorem each, and `C46G.C49V1`, which gives the content of the proof when
  it is compiled under the module name `C49V1`. The files that import these three use nothing in which they differ.
  The other three belong to cell 40, where Lean starts a search while it compiles the text: the search found another
  cover, and the theorem that the next file uses says the same. By compiling texts again 1,111 more wrong copies, in
  four families, were found and replaced. 144.8 of the 152.4 million names belong to a family of which at least one
  text was compiled again (a family here means all names that are the same once each number is replaced by one sign
  and the end of the name is left out). A few wrong copies may still remain among the sources; the compiled files do
  not depend on them. This release holds what is needed to make the files again; the folder [`rebuild`](rebuild) says
  family by family what that is, and how a file is made again and compared. As a test 300 files were drawn at random
  from the whole proof; 296 of them were compiled again from their Lean texts alone, together with the 49,274 files
  below them, and Lean accepted every one (the others stand on files that would have taken too long). 39,522 of all
  these files are the same as ours byte for byte, 2,349 more are the same in the layout in which we keep them, 7,641
  more have the same content, 3 more the same statements; the other 55 differ in things on which no proof depends or,
  one of them, in the cover that a search found. A much shorter form of the computations is in preparation. A complete
  new check of the full proof by Lean's kernel, calculations included, would take about 7.5 million vCPU-hours
  (estimated from the random sample, whose files were checked one by one, nearly all of them together with the loading
  of the files below them, on machines in full use; standard error 2.4 percent). In the sample that the kernel checked
  again one file took some three vCPU-minutes on the average and the longest more than five vCPU-hours; each needs the
  files below it.

## What was not done

* No single run has checked every step of all files, calculations included, over the final files.
* Lean's own import has never been run over all files at once; it would need several terabytes of memory. The program
  that loaded them builds the tables of Lean's environment itself and leaves on the disks what the kernel does not ask
  for.
* Most files rest on the record of their own compilation by Lean, and on the pass over the logic described above.

## The short proofs and the statement

For the release the comments of the Lean files in `short-proofs` and `statement` were edited; the code was not. The
files were then compiled from the released texts, into empty folders and over Mathlib alone, and every constant, that
is, every definition and every theorem, was compared with the files made from the texts before that change: 74,866
constants, all the same in name, type and value.

In the full proof the same files stand over its own definition files; here the definitions are repeated in `LKiteDefs`
and `L32Defs`, so that Mathlib is enough. That was compared too: every definition has the same value and every theorem
the same statement. One equation that Lean writes by itself has another form there, and 225 theorems have another
proof term, because Lean uses other auxiliary lemmas when the definitions come from other files. `Input32All.lean` was
written for the release and has no counterpart there.

As a test, altered versions of the files were given to Lean: for the kites 46 were refused and 4 were accepted,
because the altered statement is still true; for input 32 all 37 were refused. The altered versions are not in this
release.

The computations in these files are done by Lean's kernel (`decide +kernel`). No `native_decide`, no `sorry` and no
axiom beyond `propext`, `Classical.choice` and `Quot.sound` occurs. The folder `kites` also holds test files (`KBad`,
`KBad2`, `KLBad`) in which one number of a record is changed; in them the kernel proves that the test fails.

## Software

Lean 4.35.0 (commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc), Mathlib at commit
56a005855ea17e0b0958f73ec801ae140b0a1679. The second proof checker is nanoda, written in Rust independently of Lean's
kernel.
