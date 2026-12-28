# windows-at-the-end-of-a-tube

These are texts, not a program: 11,358 Lean files, 9.1 GB plain, about 250 MB packed (one stream sorted by name, window of 2^27). MAP.tsv names seven kinds, texts.list.zst holds all names. Each text has its SHA-256 in the published list of the Lean sources, but for five files, see below.

## What the files say

The files bound solutions. In one chart of the equations four of the ten unknowns, d_0 to d_3, could run to infinity together, with |d_j| <= 16 |d_i| for all of them. The space of masses is cut into cones around one mass vector, a cone into columns, and a column along its axis into parts. For most parts certificates show that this cannot happen (Five5, folder five-class-certificates-from-boxes). The parts that are left are the windows. They are closed by finished pieces of another family: a piece is a set of masses for which such solutions are bounded by one number or lie in a known tube (EndOK).

* **Covers of bands** (kinds 1 and 3): a band of a window is covered by boxes of masses, and each box lies in one finished piece at the end of a tube, or is cut between two or three of them. The kernel checks this with integer comparisons, up to some hundred boxes a file. The result: over the band, too, such solutions are bounded or lie in one of the tubes of these pieces (EndOK).
* **Joins** (kinds 2 and 4): the bands of one column or of a quarter of it give the sentence for the whole window (uBound), and the windows give the sentence for the region.
* **Parts of the middle region** (kind 5): the same windows with their tubes replaced by registered cells, new pieces over one place, and the lists and joins up to the sentence for all 2,018 columns of the region P.
* **Pieces in the order of the charts** (kind 6): 41 end pieces stated once more with the bodies in another order.
* **Lemmas** (kind 7): written by hand; the soundness of the integer tests above.

## Why there is no program here

The covers came from a planner that searched for a suitable piece for every box, over a large pool of finished pieces that grew during the work, and the writers changed several times in that week. The result of that search is what the files hold: the boxes and the piece for each of them. The text around it is a proof that is the same for every piece but for its numbers. Hence the small packed size.

## Checked

All 11,358 texts were read from the saved sources, packed, and read back: every one has the SHA-256 of the list, or for the five files below that of neutral_sums.tsv.

## Five files with a changed head

In five files of kind 5 the comment /-! .. -/ at the head named an hour or a folder. These words were taken out, in four of the files together with the bracket in which they stood; nothing else is changed, and the number of lines is the same. neutral_sums.tsv gives the SHA-256 of the five new texts. Lean stores this comment, so the compiled files of these five have another SHA-256 than ours; statements and proofs are the same.

    R1EW1.RegPMidGlue.S0PlaceV1, TwoLegsData, W23EndsV3, W3SkelV17, W3SkelV21

## What Lean reads while it compiles such a file

Only the imported modules. Some of the largest files need more than 16 GB of memory.
