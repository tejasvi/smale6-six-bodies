SLICES OF A LARGE LEAN PROOF FOR A SECOND KERNEL

What it does
  SliceLogic.lean writes one or a few compiled modules as one small file in the format of leanexport (NDJSON 3.1.0). The file holds
    - every constant of these modules in full, theorems with their proofs, as they stand in the compiled files,
    - every definition, inductive type, quotient and opaque constant that they reach, in full,
    - every theorem of another module only by its statement, as an axiom.
  The second kernel nanoda (nanoda_bin, in the bin folder of Lean 4.35.0) then checks this file on its own. So a proof of many millions of modules, which no kernel can hold at once, is checked in slices, each module in its own.
  slices_through_nanoda.py does this for a list of modules: it writes the slices, calls nanoda, compares the number of constants, and writes one line for each module. It counts nothing unless the planted modules that go in front of and behind each process came out as they must.
  lookup.cpp answers the writer's question in which file a constant stands, when the tree is too large to be loaded. A wrong answer of it costs an error, never a wrong slice: the constant is read out of the file that is named.

Two forms
  whole (--whole, or no option for the writer): nothing is left out.
  cut (--cut): in the proofs of the modules under test every place `@Eq.refl Bool b` where an equation between two closed Booleans is expected becomes an axiom of exactly this equation. What nanoda accepts then says: the theorems follow from the borrowed statements and from these equations. Every equation is counted and listed by a number of 64 bits. That they are true is not shown in this form; another pass has to compute them.
  If a slice is too large, a definition of another module with more than 2,000 terms can be written by its type only (way "types" or "thin"). What is accepted then holds whatever this definition says. What is rejected in this form says nothing about the module; it has to be asked again with the definition in full. So the program writes REFUSED only for a module that nanoda has refused with every definition in full, alone or in a slice with other modules. A rejection of the shortened form alone stands as NO ANSWER, and so does a slice beyond a limit of nanoda itself (2^31 terms, or a definition of height above 65,535). More time for a module: --limit=SECONDS.

How to call it
  bash test.sh                       builds everything in a new folder and compares with expected.tsv (about a minute; needs lean, leanc and nanoda_bin of Lean 4.35.0 in PATH, python3, g++)
  one module of an ordinary project, compiled, its folder in LEAN_PATH, `ulimit -s unlimited`:
    slice_logic each OUT My.Module --cut          writes OUT/My.Module.ndjson and small lists beside it (own: what is under test; need: the borrowed statements; cuts: the equations; ax: real axioms)
    nanoda_bin config.json                        with "export_file_path" set to that file and the other settings as in nano() of slices_through_nanoda.py; good is: "Checked N declarations with no errors" with the N of the writer's line
  a list of modules:
    SLICE=slice_logic ASKD=lookup BASE=Mathlib python3 slices_through_nanoda.py WORK list.tsv below.tsv planted OUT.tsv --procs=8 --sha     (list.tsv: module TAB path; below.tsv: the same for everything below them; the first lines of the program say the rest)
  A writer that ends with "Stack overflow detected" needs a larger stack: LEAN_STACK_SIZE_KB=33554432.
  The program gives nanoda 60 GB of address space (`60 << 30` in nano(); `--mem` is something else). A module with a long calculation can need more, whatever the size of its slice (75 GB is the most that we have seen in one that was accepted); the program then says NO ANSWER with the words "memory allocation of .. bytes failed", and a larger number there helps, until nanoda's own limit of 2^31 terms is met. A very large slice can need a larger --maxterms; the program then says NOT WRITTEN with that word.

What it does not do
  - It does not check the borrowed theorems. Each module has to be asked itself, and that no module leans on itself through others is a question to the imports, which another program answers.
  - It does not compute the equations that the cut form leaves out.
  - It reads the compiled files with Lean's own reader, and what it writes is as good as this program: the second kernel checks what it is given. Beside each slice stands the list of the constants under test; the writer stops if one of them is missing.
  - Constants marked unsafe or partial are left out and counted. No safe constant can use them.
  - No answer (time, memory, a slice that was not written) is never a yes.

The planted modules (planted.lean writes them; no kernel has seen them)
  They must be refused: False proved by True.intro; theorems that prove themselves, alone and in a circle of two; a type that is not positive; Eq.refl at the wrong level. Named as axioms: an axiom of its own, and sorryAx. Not written: a constructor without its type, a second type and a theorem with names that are taken, a constant declared twice with two values. Accepted: seven right ones. PCutF, a false statement by computation: accepted in the cut form with exactly one equation, whose number is known, and refused as a whole. K1 and K2 use a name that the writer could have given to its own axioms; since these names are drawn anew by every process, both are "unknown constant".
  One planted module has the name of a file of the proof, `CC`, and hides it. A file of the proof that uses a constant of that `CC` gets NOT WRITTEN with the words "unknown constant", and `CC` itself gets no yes either; a wrong yes cannot come of it. Give the planted one another name then, in the lists PF and PZ, in right() and as the file planted/CC.olean.

How it was used for this proof
  For the numbers in the paper the writer still called its axioms t.cut.N. On 1,600 files both versions gave the same lines. That no file of the proof uses a name that nobody declares was shown by a separate test over all files.
  The programs were run over 300 modules drawn at random from the list of the proof: in the cut form, with the equations between closed Booleans taken as given, nanoda accepted 300 of 300 (104 of them with large definitions of other modules by their type only), and in the whole form, with every calculation (--whole --limit=1800), 290 with every definition in full and 4 more with large definitions of other modules by their type only; six had no answer within half an hour each, and none was refused in full.
  Our runs needed tables with the paths of all modules and the compiled files themselves. Without them nobody can repeat the whole run; but every single module can be asked by the call above after it and what lies below it have been compiled.
