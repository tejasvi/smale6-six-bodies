# Trees of tubes over regions of the masses: nodes, walls and kills, as texts

331,464 modules `LBHPT.<tree>.<part>` of input 33, all names in `texts.list.zst`. 5,253 trees, each over one region of the masses,
for one zero of the critical equations or for two zeros that meet inside of the region.

What the parts are:

* `T<k>`, `Top`: the nodes of the tree. Every node is the union of its two halves or is covered by certified tubes.
* `KS<name>.B<k>`, `KP<k>`, `KB<..>`, `KW<k>`, `KA<k>`, `KX<k>`, `KY<k>`, `KQ<..>`, `KR<k>`: on each tube six
  statements hold (`BOXKIT1.Kill6`): no rank-3 core has its chart point in the tube, nor in one of its five images under the
  rotations by a third root of unity and the mirror `negD`; `KT<k>` carries this to the nodes.
* `H<k>`: small certificates for one zero at one mass point, used at the walls between tubes.
* `PR<k>`: the weights of 32 pair certificates are real.
* `Fr`: chart, region and root box of the tree. `Fin`: the theorem of the tree without hypotheses.

NOT in this folder: the certificates of the tubes themselves, 92,302 modules that end in `C<k>` (25 certificates of single
zeros each) and 234,693 modules `P<k>` (one certificate of a pair each) of the same trees. `texts.list.zst` does not name them.

## Size

Measured on three groups of trees (23,800 files): .3 KB packed a file for `KT` and `PR`, .8 KB for `T`, 2 to 50 KB for
the kills, 30 to 40 KB for `H`; together some 2 to 5 GB for all files, sorted by name, with a long window.

## Compiling

Lean 4.35.0. The files read no data file and start no program. The options were not collected for all of them; `MAP.tsv` has
the usual one with a question mark. The files of `KS`, `KP`, `KB` need up to some GB of memory each, `Top` of a large tree more.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 331,464 files 240,837 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
