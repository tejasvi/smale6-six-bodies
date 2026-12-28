# Links on the faces and at the seams, as texts

This folder names 8,433 Lean files that come as texts: 6,784 modules `FCL.*` and 1,649 modules `FCLS.*`. They are used in input 3, in the count of all solutions over a region of the masses, by the modules `E1F2SAP.PlugAllW5`, `KCOLL.DBLE0JoinV3`, `C2LFS.FieldsV1` and many others.

## What the files say

The region of the masses has faces and seams where the ordinary coordinates break down. There other coordinates are used, and each solution of the count has to be followed into them.

* `FCL.Ev*`, `FCLS.Ev*` (4,502 files): for the tubes in these coordinates, the rectangles of the six functions in plain numbers and the tube as an object of the count. They have the form of the files `EKSL.Ev.*`.
* `FCL.CC`, `FCL.CE`, `FCL.Nz`, `FCLS.CC` and the like: the coordinates themselves and the equations in them.
* `FCL.BS*`, `FCL.BT*`, `FCL.FL*`, `FCL.MB*`, `FCLS.BS`, `FCLS.FL*`, `FCLS.SS` .. `FCLS.SW` and the like: for one solution each, that it is present and is the same solution over a whole part of a face or a seam.
* the remaining modules are lemmas for these.

## Why texts

Several small programs in many editions wrote these files, with tables of their own. The texts are short: 4.9 KB a file for `FCL` and 3.1 KB for `FCLS` when they are packed together, measured over 6,817 files; some 38 MB for all.

`texts.list` has one module name a line. The heads of some files name the programs that wrote them and their makers by short names. These names have no other meaning. They stay because Lean keeps such a head inside the compiled file.

## Compiling

`lean -DElab.async=false`, with the files that a text imports on `LEAN_PATH`. While Lean compiles such a file it reads only the files that it imports and starts no other program.
