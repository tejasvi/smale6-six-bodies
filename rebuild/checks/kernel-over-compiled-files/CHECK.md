# What this program checks, what it proves, and what it does not look at

`bulk` reads compiled Lean modules (`.olean` files) and gives every constant in them to Lean's kernel once more, many modules in one process. It uses `Lean.Kernel.Environment.replay`, the function behind Lean's own `leanchecker`, and adds what that function passes over (see the head of `src/Bulk.lean`). It writes one line for every module.

## Two forms

| form | what goes through the kernel |
|---|---|
| whole (the default) | everything, every calculation included |
| `LOGIC=1` | every step of logic. A closed calculation, that is a place where the kernel would work out both sides of an equation `l = r` between two closed Booleans, is taken out, counted and listed. It is **not** carried out again. |

## How it is called

    export LEAN_PATH=/folder/with/the/compiled/files
    out/bulk base.txt list.txt 8 > result.tsv              # whole, 8 modules at a time
    LOGIC=1 out/bulk base.txt list.txt 8 > result.tsv      # every step of logic, calculations listed
    LOGIC=1 CUTS=cuts out/bulk base.txt list.txt 8 > result.tsv   # and the equations written to the folder cuts

* `base.txt`: names of modules that are loaded once and shared, one a line, for instance `Mathlib`.
* `list.txt`: the modules to check, one a line, the name alone or name, tab, path of the file.
* `NOSHA=/folder/one:/folder/two`: files that are only read as data are taken without their SHA-256. This is for a run in which every file has a line of its own; see point 2 below.
* `PT=64` (only `program/many-threads`): one module with 64 threads, for single files of several gigabytes. The constants are put in an order in which each stands behind those it names, and cut into pieces; every piece goes through the same kernel function over the pieces before it. The order needs no trust: a constant that names a later one, or itself, or stands in a circle, finds it unknown and is refused.

The columns of a line stand in the text that `out/bulk` prints when it is called without arguments. `program/lines/verdict_logic.cpp` holds all lines of a large run against the table of all modules: every module exactly one line, every line whole, one program, one way, the right file, no axiom beside the three.

## What a line says

* `ok`: every constant of the module has been accepted by the kernel, calculations included.
* `LOGIC ok, left N computations of M constants, sum S`: every constant of the module follows, by the rules of the kernel, from the statements of the modules it imports and from N listed equations between closed Booleans. `S` is a sum over the statements of these equations.
* `REFUSED ..`: the reason stands behind it. A refusal with `LOGIC=1` is not the last word: such a module goes through the kernel whole at once, in the same call.
* No line, or a line that names a missing file or constant, or the end of time or memory: **no answer**. It never counts as a yes.

## What is proved when a run ends without a fault

Take a set of modules that is closed under imports, every one with the line `ok` or `LOGIC ok`, all read from the same files. Then every constant in them is accepted by the rules of Lean's kernel, given the listed equations; and no module declares or names an axiom beside `propext`, `Classical.choice` and `Quot.sound` (columns 8 and 9).

## What it does not look at

1. **The calculations, with `LOGIC=1`.** A listed equation can say anything that a closed Boolean can say, also `decide P = true` with a classical decision of `P`. The list is worth as much as the calculation of the list, not more. The file `planted/by-pass/AD2.lean` shows it: a false statement that rests on a wrong calculation passes in this form, and its equation stands in the list; the whole form refuses it.
2. **Whether a file read as data is the file that has a line of its own, with `NOSHA`.** This has to be asked beside the run: the SHA-256 of all files against one table, before and after.
3. **Whether the modules fit together**: one name with one content, a home for every name that is used, no circle among the files. The folder `homes-circles-axioms` asks this. It also matters for the option `HINTS=file`, a table that says in which file a constant is declared and only saves time: with it the program can take a constant from a file that does not lie below the module. The test of homes, every name that a file uses is declared in it or below it, closes this.
4. **Constants marked `unsafe` or `partial`.** They are counted and named, not checked. A theorem that uses one is refused.
5. **What a statement means.** That is for a reader.

## Two known gaps of the form `LOGIC=1`

Both were found by reading the program, and both are shown by a planted file. In both, the whole kernel refuses the file and this form accepts it. Nothing false comes in by them as long as every equation of the list is true, because the file can only use what stands in the list; but a file that the kernel would refuse as a whole can carry a yes.

* **A file that itself uses the name which the program gives to an equation of a theorem in the same file** (`t.cut.0`): `planted/own-names`, cases K1 and K2. Used in another file, or declared by the file, the name is refused (K3, K4). The test in `homes-circles-axioms`, which asks whether every name that a file uses is declared in it or below it, finds such a file.
* **A place of calculation written with a wrong universe level**, `@Eq.refl.{2} Bool true` in place of `@Eq.refl.{1} Bool true`: case K6. The program takes the place out without looking at the level.

Whoever wants neither gap runs the whole form.
