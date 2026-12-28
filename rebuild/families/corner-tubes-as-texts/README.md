# Corner tubes, closed part by part: as texts

9,517 modules of input 3, all names in `texts.list`: `LTR3.B.<tube>` (2,321 closing files) and `LTR3.B.<tube>.P00`, `.Q00`, `.W00`, .. (7,196 files with the parts). They stand below
`RCSA1.Slice.FillLV16`, by way of the modules `K1L.*`.

A tube is a certificate `K1L.TBK.<tube>`: over a box of three real parameters it encloses one solution of a polynomial system in twelve complex unknowns. Two of the unknowns are the
coefficients of a quadratic equation for an outer root; each solution of the system gives two configurations, one for each root.

* `P<n>`, `Q<n>`, `W<n>`: parts of the box of a tube, up to forty in a file. For each part the centre polynomials and their test against the certificate, both outer roots, the six coordinates near
  each root with their bounds, and for each root a leaf that closes it (`RLF1.LeafCloseDXrG`): no end of a curve of
  solutions has its block there, in the sign class k (one of the three mixed ones) and with 19 m0 <= m4, apart from the kinds that other files treat.
* The closing file puts the parts together along a tree of halvings: `HE2EQ.SideOK 0 k S`, where `S` is the set of the blocks of both roots over the whole box of the tube and `k` the sign class of the tube. It says
  that `S` is covered by two sets, one that is excluded for every end mass (`RG.RestBoxKillAll`) and one that is closed as above, for the ends in the sign class k and with 19 m0 <= m4.

All numbers are whole numbers, and every test is computed in Lean's kernel (`by decide +kernel`).

## Size

15.4 GB of text, 2.9 GB packed; the texts are printed lists of numbers that a search had found, and go out as they are.

## Checked

Each of the 9,517 texts was taken out of a pack and has the published SHA-256 of its module.

## Compiling

Lean 4.35.0. The files read no data file and start no program. The options of the command line were not collected; `MAP.tsv` has the usual one with a question mark.
