HOMES, CIRCLES, AXIOMS: THREE QUESTIONS TO A PROOF THAT IS CHECKED IN PIECES

Why they are needed
  When Lean loads a whole proof at once, a constant that nobody declares, a module that leans on itself, or a hidden axiom comes to light by itself. A proof of many millions of modules is checked in pieces, and each piece is given the statements of the others as borrowed. Then somebody has to ask over all modules:
    1. HOMES     Is every constant that a module uses declared in it, in the library or in a module below it (reached through the imports)?
    2. CIRCLES   Does no module lie below itself?
    3. AXIOMS    Which axioms does any module declare, and which constants of the library does it use that stand for a missing proof or for trust in compiled code?
  If the answers are "yes", "none" and "none but propext, Classical.choice and Quot.sound", then the checked pieces fit together: each borrowed statement belongs to a theorem that was itself checked in its own piece, and going down from piece to piece comes to an end.

How to call it
  lean --run HomeTest.lean LIBRARY LIST        (LEAN_PATH with the library; LIBRARY for example Mathlib or Init; LIST: module TAB path of the compiled file, one a line, for all modules in question and everything below them that is not of the library)
  One line for every finding, then the sums; exit code 0 without findings, 1 with some.
    NO_HOME, HOME_NOT_BELOW     question 1
    CIRCLE, NO_FILE             question 2 (CIRCLE: on a circle or above one)
    DECLARES_AXIOM, USES        question 3
    TWICE                       a constant that two modules declare with different content
    SAME, OTHER_PROOF           a constant that two modules declare with equal content, or a theorem that two modules declare with the same statement and different proofs; no findings, only named
  bash test.sh                                 writes planted modules with one fault of each kind, asks the program about them and compares with expected.txt (half a minute; needs lean of Lean 4.35.0 only)

What it does not do
  - It proves nothing and checks no proof. It reads compiled files with Lean's own reader and asks only the three questions.
  - It takes the library as a whole as lying below every module and does not ask about the library's own files.
  - It answers for the files in LIST and for no others. Whether these are the files that a kernel has checked has to be settled by checksums.
  - TWICE is a finding to be looked at: a definition with two contents, or a theorem with two statements, has to be settled. SAME and OTHER_PROOF are not: Lean allows a theorem to stand in two modules when both say the same.
  - It keeps all files in memory and walks the imports of each module anew: good for some ten thousand modules, not for millions.

How the program was tried on real files
  A closed part of this proof, 2,610 modules with 302,382 constants and 564,721 used names (three minutes), was given to this program and to the faster ones named below. Both count the same and find nothing. Then two wrong lists were made of it: one with five modules left out, one with the files of three pairs of modules exchanged. Both programs name the same pairs of module and constant: 33 of 33 without a home and 338 of 338 whose home does not lie below in the first list, 1,170 of 1,170 in the second. In the first list the faster programs name 103 pairs more: constants of the library whose own library module is no longer imported. This program does not ask that (see above).

How the questions were asked for this proof
  Over all files of the proof they were asked by faster programs, which read the same data out of the compiled files, compare the 64-bit hash that Lean stores with every name, and walk the imports as numbers; the axioms were also read out of the list that Lean itself writes into every compiled file. These programs need tables of ours and some hundred gigabytes of memory, so nobody outside could run them as they are. Over all files of the proof the answers were: every constant has its home, no circle, and no theorem rests on an axiom but propext, Classical.choice and Quot.sound. Two things can look otherwise. One file, K40RN.CntV3, holds an unsafe counter, K40RN.V3.tickU, that rests on lcProof, an axiom of Lean's own compiler; no theorem can use an unsafe constant. The program here does not show it, because the file itself names only unsafeBaseIO of the library. And 29 files are written in Lean's module system: their .olean shows 276 theorems and 38 definitions as axioms, because the proofs and values stand in the .olean.private beside it, where Lean's kernel has checked them. The program here reads the .olean and names these 314 as DECLARES_AXIOM. The program here asks the same of any part that has been compiled, and can be held against them.
