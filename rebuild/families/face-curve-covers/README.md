# Small boxes along a curve of limiting solutions, all 120 lifts in one file: as texts

Input 3, core. Along one curve the solutions of the limiting equations come close to the face of the region, and the cells there are cut into small boxes of three parameters `t`, `ρ`, `u`. At a place of such a box a quartic equation gives the first unknown, and over one of its roots the other equations have 120 solutions, the lifts. These modules show, box by box, that 120 lifts are there and that each of them has the condition under which it is closed. That there are no more than 120 is shown in other modules.

These are texts, not a program: 27,816 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states.

## What a file says

* `FCKB.C<pair>.<block>_<n>` (21,701 files) takes the small boxes of the cell `FCJ.C<pair>.<block>_<n>`. For each box there is one theorem `B<k>`, which is `FaceJ.BoxOK A C K J 120 b N1 N2`: at every place of the box `b` that the cell `C` needs, the quartic has a root in the rectangle `N1` and a root in the rectangle `N2`, and over the first there are 120 solutions. Each has the condition `K`, unless it drops out at that place. Any two of them are different, or they are the two members of one pair that meet in a double solution, which then has the condition `J`. `K` and `J` stay variables: the theorem takes as hypotheses what other files prove about them (`In4`, `InZA..`, `InZC..`, `JOK`), and the joining modules `FCH.P..` put the real conditions in.
* `FCKG<n>.C<pair>.<block>_<n>` (4,214 files) is the same for the small boxes of several cells in one file.
* `FCKQG<n>.G<n>` (1,901 files) holds up to 32 rows of the tables behind these boxes, each in a namespace of its own. Theorem `s<k>` is `Rr.St`: at every place of one box that the row speaks of there is a solution in the stated region of a second or a third chart, over a root in the stated rectangle, with the condition `K` unless it drops out.

The words at the head of a file name the cells it takes and how many boxes it holds.

## Size

Measured on all files: 3.39 GB plain, 109 MB packed in the order of the names with zstd and a window of 128 MB (`--long=27`), about 4 KB a file.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Compiling

Lean 4.35.0 and Mathlib as for the whole proof, with `-DElab.async=false --threads=1`.

## What does not repeat

The head comments name the program that wrote the file and its maker; they are stored in the compiled files and were left as they are. There were several editions of that program, and some files were cut and joined again afterwards; that is why the texts go out as they are.
