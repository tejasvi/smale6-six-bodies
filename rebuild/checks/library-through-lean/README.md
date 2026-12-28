# The texts of the library, once more through Lean

The texts of the library were compiled again with Lean 4.35.0, each over the compiled modules of the proof below it. A text **gives the content of the proof** if the new compiled file has the same imports
as the file of the proof and the same constants at the same places of the text, each of the same kind and, in its statement and in its definition or proof, with the same constants and numbers in the same
order. Helpers that Lean makes and numbers itself (`X._proof_1`, `X._simp_1`, `X.match_1`, `X.eq_1` and a few kinds more) are compared by their content, because their numbers depend on how Lean is called;
names that Lean makes out of the name of the module are compared as they stand. The program takes a name for a helper by its form, so 53,026 constants that 969 of these texts declare themselves, with names
that begin with `eq_` or `match_`, were compared in the same way. This comparison does not look at which bound variable stands at a place or how it is named, at universe levels, at the kind of a
binder, and at the height of a definition (the number by which Lean orders the unfolding of definitions); a proof with more than 3,000 distinct parts, and any term whose written-out form is more than
sixteen times as long as its distinct parts, is compared by its distinct parts. The sum CONTENT of the folder `content-sums`, with which you can compare a file that you compiled, looks at all of
these.

| texts of the library | 357,895 |
|---|---|
| give the content of the proof | **327,198** (91.4 percent) |
| are refused by Lean or give another content | 71 |
| were not compiled again to the end | 30,626 |

* **327,198:** 326,059 exactly as published, 1,018 with the comments that they had before the texts were cleaned (a program compared the two: the same code word for word), 121 in a second run
  (some of them need an option, a folder or a program that the last column names). Of 3,000 of the 327,198 drawn at random 2,998 also have the same sum CONTENT (two were not compiled again to the
  end). So have 967 of the 969 texts that declare names with the form of a helper; one of the others was not compiled again to the end, and in `C143P2H1.MatchTubeV1` one bound variable in one proof
  has another name.
* **71:** for 42 of them the right text stands in `library-corrections`. 29 are right as published: only names, numbers or
  terms of helpers that Lean makes itself differ, or a few statements got another proof; every statement and every definition is the same.
* **30,626:** 1,831 have more than 200,000 modules below them; 1,169 were stopped because memory ran short (many want 20 to 60 gigabytes each); 169 took longer than the time they were given;
  the others were not reached. 19,765 of the open texts have sisters, the same name but for its numbers, that gave the content of the proof. The proof does not hang on them: Lean's kernel checked the compiled files,
  not the texts.
* 7,080 of the 327,198 texts (packages `NPKHL`, `NPKH2`, `NPKHR`; 6,997 of them `NPKHL.cfr1.*`) give the content of the proof with the four empty files of `rebuild/README.md` ("Four empty files").
  With all four as they are, Lean accepts them too and they prove the same theorems, but for many of them the helper constants that a tactic makes and numbers itself come out more and under other
  names, and `rebuild.py`, which does not lay these four files, does not say `CONTENT` for those.

`LEAN_RUN_OF_THE_LIBRARY.tsv.zst`, one row for each text: module; first 16 digits of the text's SHA-256; answer; modules below; option of Lean (`-DElab.async=false` or none); code; statements (`SAME`, `OTHER`, `-`); remark.
Code is `as written`, or `without code`: then the line `run_cmd do let f ← Lean.compileDeclsRef.get; Lean.compileDeclsRef.set fun d o => do try f d o catch _ => pure ()` stood behind the last import line, because our stored
files carry no compiled code. Who compiles everything from the texts does not need it.
Statements: for `OTHER CONTENT`, whether the sum STATEMENTS of the folder `content-sums` is the same for the new file and ours (`-`: not taken, or no file to compare); for `SAME CONTENT` it only
repeats the answer. The sum counts names that Lean makes out of the name of the module, and helpers of a form that it does not know (`X._f` for instance), like names of the text. So 19 of the 29 texts
that are right as published say `OTHER`, although every statement and every definition is the same.
