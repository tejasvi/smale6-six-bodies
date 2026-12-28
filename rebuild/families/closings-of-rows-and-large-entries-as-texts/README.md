# Closings of rows and entries of the large classes: as texts

8,151 modules of input 25, all names in `texts.list`.

- `S0SC.<row>_R<root>`, 6,213 modules: the closing of one row of the slab of smallest s for one root. It imports the certified
  entries of the row (`S0SR` the wide root tube, `S0SP` and `S0SL` the classes, `S0SVL` the large classes) and holds a tree
  over the rectangle of the row in A and Tau. In every cell the entries are pairwise apart and their claims reach 120, more
  than a lead point has room for (`S0SV.list_noLead`). The result is `piece : PieceC (LeadCoreSU 1)`: no lead point over the
  box of the row has its pair (u2, u3) in the wide root tube. Where the row meets one of the special zones, `piece` takes the
  certified groups of that zone as a hypothesis; where a finer row covers a part of the rectangle, it speaks of the points
  outside of that part (`holes`).
- `S0SVL.<row>`, 1,938 modules: the entry of the large classes of one row, up to several boxes in a module, each in its own
  namespace: the root tube, for every class its certificate and the test that the fibre point does not lie in it, the pair
  tests, and the entry `E` with its theorem `ent`: at every lead point over the rectangle with its pair (u2, u3) in the wide
  root tube the region of `E` (|x| above a stored bound) holds solutions of total weight at least the claim of `E`, and
  neither the fibre point nor its partner.

Both kinds were printed by programs out of the result of a search (trees of cells, certified records). The records are larger
than the texts, so the texts go out as they are.

## Size

`S0SC`: 13.9 KB plain, about 1 KB packed a file (1,274 files measured, sorted by name, long window), together some 6 MB.
`S0SVL`: about 360 KB packed a file (long whole numbers in the certificates), together .70 GB in one pack that exists.

## Compiling

Lean 4.35.0. The files read no data file.
