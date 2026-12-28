# Window kills for labels that cross a zero

489,539 files: `F1TQ.P1.*` (358,228) and `CKEEB2.*` (131,311). `make.sh MODULE OUT` writes the Lean text of a module byte for byte. `make_many.sh NAMES OUT` writes all files of the items that a list names, and searches each item once.

**What one item is.** 28,626 items, 17 files each on the average. An item is one window (a slab of s) of one tube of the near family and one pair of labels [c, c+1]. The theorem `Match.killE` says that no admissible point (in the sign class Mono, `MonoGP3n`, and with the mass law `MonoLawGP`) lies over the tube in this slab with these labels.
The proof goes over the leaves of stage one of the tube (4 or 16). Over each leaf a cover in s and T is refined until the test of every leaf passes; the leaves and the numbers are in `E.Data`, the kernel computes the tests in `E.C0`, `E.C1`, .. and `E.Hok2` puts them together.

**The program.** `program/write_item.py` takes the line of the item out of `data/items.tsv.xz`.
- `WM` and `Match` are written at once from that line.
- For the files below `E` the search runs (`search_cover.py`): Taylor models of degree two in whole numbers of 2^-80, the same arithmetic as the Lean definitions, so no last digit depends on a machine. Then the chunk files get one of five forms (`form_*.py`): the same statements, a faster kernel test.
- The depth of the cut in s (2, 4 or 6) stands in the item's line. The first 16 digits of the sum of `E.Data` stand there too: when they do not come out, the program tries the other depths by itself, so it never writes numbers of another cover.

**Data.** `items.tsv.xz` (one line an item: tube, slab, label, form); `records.zip` (stage one of the 2,195 tubes that are used: centres, slopes, squares and remainders of 23 quantities on 4 or 16 leaves); `tails.zip` (the straight-line programs of the 24 labels); `sums_of_changed_heads.tsv.xz`.

**Needs** Python 3 (tried with 3.13 and 3.14) and nothing else; the program reads only this folder (`INPUTS.tsv`: none). Lean reads no data file while it compiles these texts.

**Time.** WM and Match: a second. The files below `E`: about .2 seconds a leaf of T with its search, so 2 seconds for the smallest items, a minute for one of 200 leaves, some 20 minutes for the largest (5,000 leaves); all 489,539 files together some 900 processor hours (measured: every item once, as one process on one processor; about 6 seconds a file on a quiet machine, 9 on a crowded one). `PROCS=16` shares the work of one item, `make.sh ALL OUT LANES` writes everything.

**Neutral head.** In 27,812 of the 28,626 files `WM` the head comment (it is stored in the compiled file) named the folder of a record; here it names the record file alone. Same number of lines, nothing else changed. `data/sums_of_changed_heads.tsv.xz` has the sums of these texts. With the old head every one of them has the sum of the list.

**Not made by this folder** (`MAP.tsv`): 39 chunk files of five items go out as texts: `F1TQ.P1.W1905L24Q.E.C7` to `C9`, `F1TQ.P1.W1909L24Q.E.C8` and `C9`, `F1TQ.P1.W1913L24Q.E.C4` to `C9` and `C39` to `C41`, `F1TQ.P1.W1918L24Q.E.C4` to `C9` and `C38` to `C45`, `F1TQ.P1.W1923L24Q.E.C4` to `C9` and `C39` to `C43`. Written by this program they come out with other bytes; all other files of these five items, `E.Data` and `E.Hok2` among them, have the sums of the list. `texts.list` has the names of the 39 texts, one a line; the pack of this folder holds them, and `TEXTS.tsv.zst` beside it says for each its SHA-256.

**Checked.** All 57,252 texts `WM` and `Match`: the sums of the list. Whole items: all 28,626, each written once and held against the sums file by file (4,137 items by this folder as it stands, 24,489 by its earlier editions of December 27, 2026): every one of the 489,500 files that are not among the 39 texts above has the sum of the list (a `WM` with the neutral head: the sum in `sums_of_changed_heads.tsv.xz`), no exception.
`program/write_item.py --names` prints exactly the names of the list.
