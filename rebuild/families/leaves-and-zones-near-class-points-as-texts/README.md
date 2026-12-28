# Zones near the class points, small files as texts (inputs 24 to 27)

5,665 Lean files, all names in `texts.list`, and nine files of library kind in `names/library-like.txt`. The large files of the same family, the records of the leaves (`S0EREC.E<zone>m`, `a`, `q`, `cm`, `pq`), come out of the program in the folder `leaf-records-near-class-points`.

The files treat configurations with a light mass `m1 = s^2`, `0 < s <= 1/128`, next to two nearly equal masses `m2`, `m3`. The parameters are `A = (m2 - m3) / ((1 - m1) m1)`, `Tau = (1 - t^3) / m1` (`t` is the parameter of the chart) and `p = 3 A + i Tau`. A class point is a value of `p` at which a light body escapes in the limit `s = 0`. Next to it five solutions are known, ten where two classes meet, and they can be followed down to mass zero.

A zone is a disc of `p` round one class point, radius 3/16 to 49/64 (less 2^-30); in nine zones some small discs round other points are left out. A zone is covered by leaves. Every leaf has a record (the other folder) and a zone leaf with a few whole numbers (`n`, `p`, `b` here); the zone theorem (`ZTE`) puts them together.

| family | files | text, plain | what a file says |
|---|---|---|---|
| `S0EXB` | 2,989 | 95 KB | base boxes of `(s, A, Tau)`, mostly four or five, at most 31: no configuration of the chart over the box has its root `u2` in the disc given with it (`BoxExcl`) |
| `S0EREC.E<zone>n<number>` | 1,919 | 97 KB | up to forty zone leaves in chart B |
| `S0EREC.E<zone>p<number>` | 436 | 38 KB | up to twenty zone leaves in chart B with two solutions close together |
| `S0EREC.E<zone>b<number>` | 209 | 41 KB | up to twenty zone leaves in chart A |
| `S0EREC.ZTE<zone>` | 24 | 157 KB | the zone theorem |
| `S0EREC.ZEE<zone>` | 24 | 3 KB | the numbers at the class point, each in a certified disc, and a rectangle round the point |
| `S0EREC.Sym..`, `PairSym..` | 64 | 32 KB | patterns of exponents |

Chart B holds the points with `|p - pE| <= 28 eps^2`, where `pE` is the class point and `eps = s^(2/5)`; its coordinates are `eps`, `(p - pE) / eps^2` and `A`. Chart A holds the rest of the zone, with the coordinates `eps_A`, `m`, `A`, where `eps_A^2 = p - pE` and `eps_A^5 m^3 = s^2`.

## What a zone leaf and the zone theorem say

A leaf is certified at a configuration (`S0SZ.ZAt`) if three things hold. The point `(A, Tau)` lies in the rectangle of the leaf. The leaf has a root `(u2, u3)` in its two discs. And if the configuration has this root, then the regions of the leaf hold genuine solutions of total weight at least 5 (10 in the zones `E405` and `E406`), and neither the configuration nor its mirror image is counted among them.

`S0SZ.ZoneOK`, the zone theorem: at every configuration of the chart with `0 < s <= 1/128` over the zone, some leaf of the list is certified. The count of solutions in inputs 24 to 27 uses this.

## Size

Measured: all 5,665 together 96 MB packed (sorted by name, zstd with a long window), 0.6 GB plain. Every text was read back out of the pack and has the SHA-256 of the list of the Lean sources.

## Where the numbers come from

`S0EXB`: a search in exact numbers that halves a box until the test holds; the texts are the result. `n`, `p`, `b`: the numbers of a leaf follow from its record by plain formulas; the texts are small, so they go out as they are. They compare numbers with the records that the program of the other folder writes, and are made for the published bytes of those records.

## Compiling

Lean 4.35.0, options in `MAP.tsv`. No file reads a data file or starts a program.

## Stored heads

The first comment of a text (`/-! .. -/`) names the program that printed it, some also a date; the compiled file holds the same comment. The text of `S0EREC.EC0RecV1` (library kind) has one more word on its maker in line 12 of its head; a neutral word there changes nothing but the stored comment.
