# Regions closed by tubes (input 35): as texts

57,570 modules whose Lean texts go out as they are. `texts.list` has all names, one a line, sorted. `MAP.tsv` has one line for each kind; every name stands in exactly one of them. 18 further names of these families stand in the common library and are not counted here.

## Regions of two parameters (`K4P2F`)

A region `C<number>..` is a rectangle in two real parameters. Over it stand solutions of a system of polynomial equations in seven unknowns. They are held by tubes; the tubes stand in lists `S<n>`, certificates for places where two solutions meet in lists `F<n>`. These lists are not in this folder: programs of the companion part write them.

| names | number | content |
|---|---|---|
| `L` | 2,357 | the lists `S<n>` of a region together; every tube has passed its test |
| `QF<a>_<b>` | 2,346 | the lists `F<n>` together; every certificate has passed its test |
| `Q<a>_<b>_<g>` | 40,948 | part `g` of the region: trees of rectangles with two tubes or a certificate at each leaf, their tests, their joins |
| `Q<a>_<b>xU` | 503 | the parts joined into one tree |
| `Q<a>_<b>xS<..>` | 6,795 | tests along the common edges |
| `Q<a>_<b>xR<n>` | 2,268 | the numbers at the leaves name entries of the lists |
| `Q<a>_<b>x` | 500 | the region as a whole: `valid` |
| `Q<a>_<b>` | 1,853 | a small region in one file: `valid` |

`valid` states `ValidTubeIS` for the rectangle and the tube made of all leaves (module `HpG354L.TubeMasterV1` of the library): the tube is closed; over every pair of real parameters it holds finitely many zeros of the system; for every pair in the rectangle and every zero in it over this pair, the tube holds all points near that zero that stand over the rectangle; and every zero in it has the property `KillPredRealWInScope`, the exclusion that the proof of input 35 uses.

## The packs

The texts lie in one pack, `tube-regions-and-cover-parts_00.tar.zst`; its table names every module with its SHA-256. The pack holds 3,702 more texts, `LC2EW..` (parts of covers); those are written by the program in the folder `more-trees-with-computed-inverses` too.

## To compile them

Lean 4.35.0, one file: `lean -j 1 -DElab.async=false -o OUT.olean FILE.lean`. A file reads nothing but the modules that it imports. The regions need the lists `S<n>` and `F<n>` first.
