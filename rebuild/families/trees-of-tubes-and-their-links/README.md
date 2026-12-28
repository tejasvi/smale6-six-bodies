# Trees of tubes over two parameters and their links, as texts

This folder names 59,855 Lean modules of input 35 that go out as texts. `texts.list` holds the names, one a line, sorted. `MAP.tsv` says what each kind of file states.

## How the files hang together

* `E3CFX.*.S000`, `S001`, ..: the data. A tile is a small box of the two parameters x2 and x3. For each of the seven unknowns it has a polynomial in the two parameters and a radius, all as whole numbers. The kernel carries
  out the test `checkTileG` on every tile: over the whole box there is exactly one solution of the seven equations inside the tube around these polynomials (Krawczyk's test with polynomial models), and a sign condition on it
  excludes it, or it is its own mirror image.
* `E3CFX.*.Tree`: a tree that cuts a larger box into the tiles of its data files, and the theorem `tube_ok` with four facts of the joined tube: it is closed, over each point it holds finitely many solutions,
  they lie in its interior, and each of them is excluded.
* `E3CFX.HYB*.Tree`: links. At a point that the boxes of two trees have in common the solution of the one is the solution of the other.
* `C93SST.*`: for one curve of masses, which tube goes on in which along the common sides of the boxes. These files are small; most of them hold a list and the check of this list by the kernel.

The general statements behind the tests stand in the library (`CTK.*`, `C93SST.Kit.*`), not here.

## Where the numbers come from

A floating-point program found the approximate solutions and cut the boxes until the test held. Nothing rests on that program: the kernel tests the numbers in the texts. It is not in the release.

## Size

28.0 GB plain and 8.7 GB packed, nearly all of it the digits of the data files (34,543 files). The other 25,312 files are a very small part of it.

## The texts

Every text is held against the published list of SHA-256 sums of the Lean texts for the shorter closing text. Some heads of the texts name the programs and makers that wrote them first; these short names have no other
meaning. They stay because Lean keeps such a head inside the compiled file.

What Lean reads while it compiles such a file: only its imports. Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 59,855 files 2,288 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
