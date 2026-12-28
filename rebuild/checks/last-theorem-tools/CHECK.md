# Programs around the last theorem

Seven small programs. They answer four questions that come up when the last file of a very large Lean proof is written, or when one of its files is exchanged. All of them read compiled files (`.olean`) of Lean 4.35.0; none needs a network or a fixed path. `lean` must be in `PATH`; for real files `LEAN_PATH` holds the folders of Mathlib and of what Mathlib stands on.

## 1. How is the last text compiled without loading everything below it?

    bash program/compile_light.sh TEXT.lean MODULE LIGHT FOLDERS OUT

A text that only *uses* theorems of an imported module needs from the files below that module only those that declare the constants of their statements. `LIGHT` names some modules that, with everything below them, declare all these constants. Every direct import that does not lie below `LIGHT` is taken with all its constants and all its stored data; only its import list is cut to `LIGHT` (`cut_import_lists.lean`, which compares every constant and every stored axiom list afterwards). Then Lean compiles the text.

*What is proved when it ends with* `COMPILED`: Lean's kernel accepted every theorem of the text, given the imported theorems. The compiled file is the same, byte for byte, as over the whole files, because it stores the names of its imports and not their contents. This holds as long as Lean gives no warning for the text. A warning is stored together with the path under which the text was handed to Lean; two compiles under different paths then differ in these bytes, and `same_statement.lean` says `SAME` for them. This was tried on two files of the proof with some 567,000 files below each of them (28 and 32 minutes over the whole files, 215 GB of memory; 38 seconds and one minute of Lean in this way; the same SHA-256 both times) and in the small example below. For the last theorem itself the way over the whole files was not gone: Lean would need some 6 TB of memory for it.

*What it does not look at*: whether the imported theorems are right. Each of them is the matter of its own file. A constant that is needed and lies outside of `LIGHT` gives the error "unknown constant"; it never gives a wrong yes.

For the last theorem of this proof the text has 101 direct imports; 41 of them were taken as cut copies. `LIGHT` has 70 modules, with 202,019 files at or below them. One compile takes 39 GB of memory. Lean itself needs two minutes; before it the script reads the 202,019 files and lays a link for each, which took some twenty minutes on a busy machine.

## 2. Which files does the last text stand on?

    lean --run program/imports.lean FILELIST > IMP          # module and import list of every compiled file
    program/closure TABLE THREADS OUT ROOTS IMP [IMP2 ..]   # built from closure.cpp

`OUT.tsv` has exactly the modules at or below the import lines of `ROOTS`. `CLOSURE_DONE WHOLE` means: every import that was followed has a file in `TABLE` and an import list. For 181 million modules and 1.3 billion imports it takes some 140 GB of memory and one to three minutes on 64 threads. It says nothing about what the files contain.

## 3. Is a new file good in the place of an old one with the same name?

    lean --run program/same_statement.lean LIST OUT

`SAME` means: every constant that both files have is the same, theorems in their statement, definitions in their value too; no import line goes; no axiom comes in; the stored axiom lists name only `propext`, `Classical.choice`, `Quot.sound`. The proofs may differ. *Not asked*: whether the kernel accepts the new proofs (run Lean's kernel over the file), and whether a file above names a constant that the new file no longer has (the output names all constants that go).

## 4. The list of all files after some fell, some were exchanged and some came in

    program/file_list BEFORE FALLS EXCHANGED NEW OUT        # built from file_list.cpp

One pass over sorted tables. It stops at every name that stands twice, that is not where it should be, or whose former checksum is another one.

## The examples

`planted/run_planted.sh OUT` builds a proof of four small files, runs every program on it and on eight wrong inputs that must be refused, and ends with `ALL_AS_EXPECTED` (half a minute, no Mathlib needed). `planted/expected.txt` holds its output.
