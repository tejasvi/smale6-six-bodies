# Pole certificates over common trees: 2851 files as texts

Lean files `I23PEPC.*` (2375) and `I23PEPD.*` (476) of input 3. Each belongs to one module `MixTMCensusP<name>` of the list of certified cells that touch a pole and carries its name.

For every certificate `c<k>` of that module the file has

* `c<k>_in`: by `decide +kernel`, the numbers of the certificate lie inside the numbers of one common root;
* `c<k>_z`: so the tree of checks of that root holds for the certificate too, and gives `RestBoxKillAll` for its whole cell, for both values of the switch `lf`: every end of a curve of solutions whose limit point lies in the cell satisfies the condition `Red9At` that the last step wants, apart from ends of three kinds that other files treat (`CBG1.AnyIso`, `Rc0cR1.MonoACond`, `EqCubesAt`);
* `c<k>_zA`, `_zB`, `_z19`, `_A`, `_B`: the same statement in the forms that the files above read (one value of `lf`; the part with the fifth coordinate at least 1/19).

The numbers and the trees of the roots stand in other files, `I23PEPR.*`: many certificates share one tree, so it is checked once. `I23PEPC` uses the trees with the plain checks, `I23PEPD` those with two more kinds of leaves.

These are texts, not a program. Two short programs printed them out of the list of the roots and the trees that a search had found (their names stand in the stored heads); the texts are small, so they go out as they are. `texts.list` names all of them; each has its SHA-256 in the list of the Lean sources. The packs lie with the packs of texts under the name of this folder.

Size: 14.8 MB, .37 MB packed (all files, measured).

Lean 4.35.0, options `--threads=1 -DElab.async=false`. Lean reads nothing but the imported files while it compiles them.
