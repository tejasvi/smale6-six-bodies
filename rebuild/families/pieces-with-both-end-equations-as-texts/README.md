# Pieces of tubes, settled with both end equations: texts

3,965 Lean files, the whole package `SLAX`. They go out as texts, there is no program for them here.

Beside the first double curve of input 3 the solutions of the position equations are followed along tubes. The folders `leaves-over-tube-pieces` and `leaves-over-tube-pieces-second-part` hold the files that take many pieces of such tubes at a time; here are the pieces that need the more general test, one piece in a file.

## What a file says

`no_end_p` and `no_end_m`: over the region of the piece no end of a curve of solutions satisfies both end equations, for either sign. `kill` says the same for the census: let `Q` be a property of points; the file that uses this one chooses it, and hands on that the last coordinate of every point with `Q` is a real number in a fixed interval and that the point is of the class and orientation treated here, with s^3 above a fixed bound, Re a2 < 0 and a fixed sign of Im a2 (`PtOwn`). If a datum of the census runs inside the piece, then every point with `Q` whose position part lies in the set of this datum, or whose mirror image does, lies in a box `B` with `RestBoxKillAll B` (`KillQ`): every end of a curve of solutions whose limit point lies in `B` satisfies the relation `Red9At` that the last step wants, apart from three special kinds that other files treat.

## What stands in a text

The box of the piece, polynomials for the unknowns with their radii as whole numbers, the leaf (a record of whole numbers) and the tests, each evaluated by the kernel. The numbers were found by a search with floating-point numbers; nothing rests on how they were found.

## The packs

`texts.list` has the names. The texts lie in the final packs of this folder, with a table of name and SHA-256. A text reads nothing but its imported modules and starts no program; Lean 4.35.0. The option that matters (`Elab.async false`) stands in the text itself.
