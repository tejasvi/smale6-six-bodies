# Solutions at single masses on the walls of the cells, as texts

20,408 Lean files of the package `CXM`, named in `texts.list`, one a line. Each file belongs to one closed cell (a region of the three mass ratios with a finite list of tubes of solutions over it) and to one mass with rational coordinates on its wall or inside it.

What such a file proves:

* `K1`, `K2`, ... are small discs around solutions of the field equations at this mass; a contraction test in whole numbers shows that each holds exactly one solution.
* `in1`, `in2`, ... : every solution in the disc lies in the tube of the cell. Two cells that meet at the mass are joined through these discs.
* `all`, where the file has it: over this mass the tubes of the cell hold no other solution.

The mass, the discs and the approximate inverse matrices were found in floating point arithmetic; nothing of that is trusted, all tests are whole-number tests evaluated by the kernel.

The start values of the search are not kept in one table, therefore the finished texts are given. They are small and are packed beside this folder, sorted by name.

Lean 4.35.0. A file reads nothing and starts nothing while it compiles; its imports are the record of its cell and the kit of the test.
