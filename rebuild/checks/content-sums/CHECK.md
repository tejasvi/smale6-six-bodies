# What two equal sums say

**Call.** `bash content.sh FILE.olean` prints CONTENT and STATEMENTS. Compare them with the line of the file in the list.

**CONTENT is the same.** The two files hold the same constants: the same names, kinds, universe parameters, statements, and the same definitions and proofs, down to the names of the
bound variables, and the same list of imports. For Lean's kernel, and for every file that imports them, they are the same, apart from
what the section "What is not compared" names.

**Only STATEMENTS is the same.** The two files prove the same theorems under the same names, but not in the same way, or they differ in a constant that no statement names. This is
the usual case for a certificate whose numbers were searched anew. Whether the new proofs are right is not said here: that Lean accepted the file when it was compiled says it. A file
that uses `sorry`, an axiom of its own or a proof by compiled code (`native_decide`) never has the sum of a file that does not.

**Neither is the same.** The files can differ in a statement, or in a definition that a statement names; then it is another text, or a wrong one. But the same text gives this too
when our file was compiled under another module name (then private names and the names of some instances are others), or over another build of a file below it, in which a definition
had another height, the number by which Lean orders the unfolding of definitions (then every statement, definition and proof is the same). A text that starts a search while Lean
compiles it (`cell-40-boxes-and-planners`) can come out with another plan, and it can lack a theorem when the search left a part open.

## What is not compared

Comments, the stored ones too; positions; warnings; compiled code; what attributes and other extensions store (a `simp` attribute, a notation); the layout and the load address; the
order of the constants; the module name inside a private name; the numbers that Lean gives to the small lemmas it makes by itself (`thm._proof_1`, `f.match_1`): such a lemma counts by
what it says. A lemma of that kind that belongs to another file counts by its name without the number. Two universe parameters or bound variables of one constant whose names differ
only behind `_@` count as the same name.

## How it was tested

* `python3 planted/test.py` (one minute, Lean alone, no Mathlib): `planted/Base.lean` is changed in 38 ways, one at a time. Ten changes must not touch the sums (comments, blank lines,
  another folder, another option, another module name, another order), the others must change CONTENT, and STATEMENTS exactly when a statement is touched. Both programs make every sum
  and have to agree. `planted/expected.txt` is the output.
* The two programs, which share no code, gave the same sums for 1,993 files drawn by lot from the proof.
* 16 files of the proof were compiled again from their texts: the sums were those of our files.
