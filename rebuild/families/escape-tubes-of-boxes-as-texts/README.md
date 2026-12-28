# Escape tubes of boxes, as texts

11,829 Lean modules in three packages go out as texts, because the texts are short: 1.34 GB plain, 0.5 GB packed for all of them (sorted by name, `zstd --long=27`). `texts.list` holds the names, one a line, sorted. Each text has the SHA-256 of the list of the Lean sources.

| package | files | plain | packed |
|---|---|---|---|
| `NPCG2Esc3` | 8,059 | 923 MB | 345 MB |
| `NPCG2Esc3F` | 2,025 | 223 MB | 83 MB |
| `NPCRB1Esc` | 1,745 | 198 MB | 74 MB |

## What such a file says

A box of the parameters is closed by listing all its solutions as tubes: polynomials in the parameters with radii, given as integers. For most tubes the library has one rule. A few of them, called escape tubes here, hold solutions in which one quantity `q` may be zero inside the box; they need a rule of their own, which stands in the library package `N3ESC`. One file treats all escape tubes of one box, or of one leaf of a box.

* `bo`, `ro`: the box and the enclosure of the root of the system on it; `root_okq`: the kernel checks the enclosure.
* `cr_116`, `cr_117`, ..: the numbers of the tubes, one for each class of solutions; the number is the place of the class in the list of that box. `rS_116`, ..: the scales.
* `hc_116`, ..: the kernel computes the test of the tube and it answers yes.
* `escs`: the list of these tubes. `esc_ok`: each has the facts that the closing theorem asks. `esc_sep`: they are apart from one another.
* `esc_cross`, `esc_crossPdl`, `esc_crossUk`, `esc_crossVk`: they are apart from the tubes of each of the other kinds on the same box, as soon as a test on integers says so. The file above runs that test.
* The same names with a `U` at the end (`esc_okU`, ..) say the same for a box inside of this one, whose root was taken over from here; `esc_okBU` for a box with a root of its own.

The files that use them close the box: `NPCG2Close..` and `NPCRB1.Close..`.

## The names

`NPCG2Esc3.N3C12_s109o512_r1_000.s109o512_r1_g00013`: `s109o512_r1` names the strip of boxes (109/512 is its place), `_000` the group, `g00013` the number of the box. A name that ends in `__k2_0_0_2` is a leaf: the box was halved twice in each direction and this is the piece with the places 0, 0, 2.

## Where the numbers come from

A numerical search found the tubes and rounded them to integers; a program wrote the numbers into this form. Nothing of the search has to be trusted, the kernel checks each file by itself.
The head comment of a text names the program and the record it was written from; these are only labels. The texts read no other file while Lean compiles them.
