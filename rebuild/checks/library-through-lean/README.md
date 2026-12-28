# The texts of the library, once more through Lean

The texts of the library were compiled again with Lean 4.35.0, each over the compiled modules of the proof below it. A text **gives the content of the proof** if the new compiled file has the same imports as the
file of the proof and the same constants: the same names, kinds and statements, and the same definitions and proofs, term by term.

| texts of the library | 357,895 |
|---|---|
| give the content of the proof | **327,198** (91.4 percent) |
| are refused by Lean or give another content | 71 |
| were not compiled again to the end | 30,626 |

* **327,198:** 326,059 exactly as published, 1,018 with the comments that they had before the texts were cleaned (a program compared the two: the same code word for word), 121 in a second run
  (some of them need an option, a folder or a program that the last column names).
* **71:** for 42 of them the right text stands in `library-corrections`. 29 are right as published: only names, numbers or
  terms of helpers that Lean makes itself differ, or a few statements got another proof; every statement and every definition is the same.
* **30,626:** 1,831 have more than 200,000 modules below them; 1,169 were stopped because memory ran short (many want 20 to 60 gigabytes each); 169 took longer than the time they were given;
  the others were not reached. 19,765 of the open texts have sisters, the same name but for its numbers, that gave the content of the proof. The proof does not hang on them: Lean's kernel checked the compiled files,
  not the texts.

`LEAN_RUN_OF_THE_LIBRARY.tsv.zst`, one row for each text: module; first 16 digits of the text's SHA-256; answer; modules below; option of Lean (`-DElab.async=false` or none); code; statements (`SAME`, `OTHER`); remark.
Code is `as written`, or `without code`: then the line `run_cmd do let f ← Lean.compileDeclsRef.get; Lean.compileDeclsRef.set fun d o => do try f d o catch _ => pure ()` stood behind the last import line, because our stored
files carry no compiled code. Who compiles everything from the texts does not need it.
