# What this program checks, what it proves, and what it does not look at

`fastcheck` loads a compiled Lean module TOP with everything below it into ONE environment, gives every constant of TOP to Lean's kernel, and then, if a list is given, the constants of the listed modules once more over the same environment.

## How it is called

    export LEAN_PATH=/the/library
    fastcheck-whole --threads 64 --table table.tsv --top-file Top.olean Top                               # TOP over everything below it
    FASTCHECK_ALSO=list.txt FASTCHECK_TIMES=1 fastcheck-whole --threads 64 --table table.tsv --top-file Top.olean Top   # and the modules of list.txt, whole
    FASTCHECK_ALSO=list.txt FASTCHECK_LOGIC=1 fastcheck-both  --threads 64 --table table.tsv --top-file Top.olean Top   # the same, every step of logic, closed calculations listed

* `table.tsv`: module, tab, path, one line for every module that is not in the library. More lines than needed do no harm; a missing one ends the run with the name.
* `list.txt`: names of modules below TOP, one a line. `FASTCHECK_ALSO=imports` takes the direct imports of TOP.
* `FASTCHECK_PLANTED=name,name`: modules of the list that hold a planted fault. Each of them must be refused and every other one accepted; otherwise the last line says FAIL.

The last line is `FASTCHECK OK ..` or `FASTCHECK FAIL ..`, the exit code 0 or 4. No last line means no answer, and never counts as a yes.

## The two forms of the second pass

| form | what goes through the kernel |
|---|---|
| whole (both programs) | everything, every calculation included |
| `FASTCHECK_LOGIC=1` (`fastcheck-both`) | every step of logic. A place where the kernel would work out both sides of an equation between two closed Booleans is taken out, counted and summed, not carried out again. It is the form `LOGIC=1` of the program in the folder `kernel-over-compiled-files`, function by function, with the same numbers and sums |

TOP itself always goes through whole.

## What is proved when the last line says OK

1. **The set is complete and in order.** Every module below TOP was found and read, in the order of Lean's `import`; every import of every module stands before it.
2. **The names fit together.** No two constants have the same name, except where Lean's own import allows it: the same statement, judged by Lean's own function. This is what a set of single runs cannot see.
3. **The table is right.** Every constant of every module was asked for by name with Lean's own `Std.HashMap.get?`, and the answer was the very object of its file (`LOST 0, WRONG 0`); the entries were counted, so nothing else stands in the table.
4. **TOP** is accepted by Lean's kernel, at trust level 0, over that environment, and declares no axiom.
5. **Every module of the list** is accepted in the form that was asked for, and declares no axiom. What the kernel makes itself (constructors, recursors, the data of inductive types) was compared with the file, both ways.
6. **No file changed during the run**: device, inode, size and change time of every file, at the end once more.

## What it does not look at

1. **The modules below TOP that do not stand in the list.** Their constants are taken as the files state them. Whether these are right is the work of the folder `kernel-over-compiled-files`, module by module. Only both together say that the closing theorem is proved.
2. **Whether a name lies below the module that uses it.** A listed module is checked over the environment of TOP, which is larger than what it imports. A file that uses a theorem of a module that it does not import passes here (planted case `NL1PFar`), and so would two files that lean on each other. The folder `homes-circles-axioms` asks this.
3. **Which files these are.** It computes no checksums. Compare them with the published list before and after.
4. **Axioms below.** It names axioms that TOP or a listed module declares, not those of other modules. `homes-circles-axioms` asks all files.
5. **In the whole form: the use of `sorryAx`, and the numbers that a file stores beside its terms** (hash, loose variables). `sorryAx` is an axiom of Lean's own library, so the kernel accepts a proof that rests on it. The planted files `FL.Sorry`, `NL1PGap` and `FL.Hash` pass in the whole form and are refused with `FASTCHECK_LOGIC=1`.
6. **In the light form: the calculations.** A listed equation can say anything that a closed Boolean can say. The planted files `FL.Left`, `NL1PCalc` and `K0` hold a false calculation: they pass in the light form, with the equation counted, and are refused whole.
7. **Constants marked `unsafe` or `partial`.** They are counted, not checked.
8. **What a statement means.** That is for a reader. Notations, simp sets and the like are not made; the kernel does not use them.

## Two known gaps of the light form

Both are shown by a planted file that the whole form refuses. Nothing false comes in by them as long as every equation of the list is true, but a file that the kernel would refuse as a whole can carry a yes.

* **A place of calculation written with a wrong universe level**, `@Eq.refl.{2} Bool true` in place of `@Eq.refl.{1} Bool true`: case `K6`. The program takes the place out without looking at the level.
* **A file that uses the name which the program itself gives to an equation.** The second pass works under names of its own: the theorem `t` of the file is checked as `G1Again.t`, and its equations are called `G1Again.t.cut.0` and so on. A file that uses the name `t.cut.0` is refused (`K1`, `K2`); one that uses `G1Again.t.cut.0` passes (`K7`). The test that every name which a file uses is declared in it or below it finds such a file.

Whoever wants neither gap runs the whole form.
