# The text that puts the proof together

* `MainAllMassesW4.lean` proves `N6Final.AllMassesW4.mainTheorem6_all_masses : C133N6.MainTheorem6`, without
  hypothesis. It joins the tables of the cells and the theorems that close every statement that the tables leave open.
* `SixBodiesW4.lean` puts the theorem in textbook words with the help of `statement/STATEMENT6.lean`: for all positive
  masses only finitely many central configurations have body 0 at 0 and body 1 at 1; the classes are finitely many;
  the relative equilibria are finitely many.
* `PRINTED_BY_LEAN.txt` holds the lines that Lean printed for these theorems: the three axioms on which they rest.

Both files import modules of the full proof and can be compiled only with them. They are here to be read. Their code
is that of the compiled files, letter by letter, which a program has compared; the comments were written for this
release, and the files were not compiled again with them.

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

For a theorem out of an imported file Lean takes the list of axioms that it stored in that file when the file was
compiled; what a proof names in files that are not loaded is not looked up again. That is why the separate readings of
all files are needed.

SHA-256 of the compiled file of the module `N6Final.MainAllMassesW4`:
`fa30f187274df4b19b6028d1bea9b955c703d3d17fcc2dd057bfe14cf5ebd44c`.
Lean gives two warnings for this text (a variable that is not used) and stores them together with the path of the
text. A file that you compile under another path therefore has another sum, and so does this copy, whose comments were
written for the release; `same_statement.lean` in `rebuild/checks/last-theorem-tools/program` says whether its
contents are the same.
