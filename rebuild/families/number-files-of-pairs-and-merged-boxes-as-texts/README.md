# Number files of pairs and of merged boxes

These are texts, not a program: 1,838 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. They belong to the number files of the folders number-files-of-boxes-with-up-to-120-tubes and number-files-of-boxes-with-120-tubes, which write the other 36,000 files of this kind with a program, and they are used in inputs 24 to 27.

## What the files say

Near each of two roots of a limit equation the solutions of a system of polynomial equations fall into 120 classes. A number file belongs to one small box of the three parameters and holds a tube for each class: a polynomial in the parameters for every unknown (coefficients as whole numbers, in hexadecimal digits), an approximate inverse, radii, and keys that tell two tubes apart. Whether the numbers are right is decided in other files, by the kernel.

* `NRL1.PP...RecV1` (1,065 files): boxes where two solutions come so close to each other that one tube holds both.
* `NPBS3C...MRecV1` (730 files): boxes in a chart at the corner, where the 120 tubes come from two runs: six of them follow the real and the imaginary parts of the solution.
* `names/corner-boxes.txt` (43 files): parts of larger boxes in the same charts.

## Size

15 GB plain, 0.47 GB packed (sorted by name, `zstd -16 --long=27`).

## Why texts

Every one of these files needs its own chain of two or three programs, and they are few. The texts are the shorter and the safer way.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Comments

The comment at the head of a file names the writing program, its maker and the record by short names. These names have no other meaning.
