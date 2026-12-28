# Windows, tight boxes and records of certified roots: as texts

224,122 modules whose Lean texts go out as they are, in place of a program. They are used in input 3, the family `FFE1` in input 2 too.
`texts.list` has all names, one a line, sorted. `MAP.tsv` has one line for each kind; every name stands in exactly one of them. 153 further names of these families stand in the common library and are not counted here.

## What the files say

All of them speak about certified roots: a root of the equations over a small box of the parameters, given by a certificate that stands in another package.

| names | number | content |
|---|---|---|
| `DL2bLean1.EBW.P<record>_<window>` | 140,060 | windows near a curve on which one of the equations has a zero. For one window: the tight box of the root (`S<n>`), the numbers (`E.Data`), the checks, one for each small box and label (`E.C<n>`), the checks put together (`E.Hok<n>`), and the result: the root is excluded over the window for the labels named in the head, for points with a real positive ratio r_K = m4/m0 in the sign class Mono (`MonoGP3n`) (`WM`, `KQ<n>`, theorem `kill`). Some windows have several trees `T<i>g<j>` in place of `E` |
| `DL2bLean1.EB` | 6 | the general theorems behind the windows, and covers that join them |
| `K03HGK3.TightB..`, `K03HGK3.TightC..` | 47,136 | tight enclosures of a certified root over the small boxes of a finer grid, one theorem `tight_<k>` for each |
| `K03HGK3`, the rest | 84 | a tube round a curve cut into cells, each cell free of solutions of the wanted kind |
| `LKEQ` | 15,883 | rows: one certified root and one cell of the third parameter; the root is excluded there for every label but one (`killNe`, `killNeW`) or for all (`killDead`) |
| `FFE1` | 13,891 | records of certified roots in one corner of the space of masses: the tube of the root, that there is no second root in the box, the test of the record; and their joins |
| `SWTRKCD1` | 2,499 | boxes split into small squares by trees, each square free of solutions or with a smaller rest that another file closes |
| `RCRK1S1H1` | 1,753 | the middle step of a cover in three steps |
| `D5NU` | 1,487 | a tight record is excluded over its whole box because the smaller records inside it are: in the heavy range (19 m0 <= m4, m0 + m4 at least 10^4 times the sum of the other masses) and for points of the sign class Mono (`GaugeMonoR`) |
| `FOF1V`, `FOF1C`, `FZ1C`, `FOF1RZ` | 1,323 | rows and records with their seven cells of the third parameter, and the seven statements that exclude a root and its mirror images, for points of the sign class Mono (it stands inside the definitions of the seven sets) |

## Why texts and not a program

They come from many generators. The large ones were changed while they ran (of the one for the windows alone more than a dozen editions are kept), and further small programs rewrote a part of the output; which edition wrote which file was not worked out. The texts hold every number that Lean checks, and they fold up well.

## Size

Files packed one by one (zstd -19): a file of checks of a window 1.2 KB (57 KB plain), a file of tight boxes 12 KB (40 KB plain), with 256 small boxes 92 KB (843 KB plain), a file of rows 53 to 107 KB (266 to 644 KB plain), a file of records of `FFE1` 34 KB (189 KB plain), a middle step 11 KB (489 KB plain).
Each family stays below 2 GB. All together take at most some 4 GB, less when they are sorted by name and packed with a long window.

## To compile them

Lean 4.35.0, one file: `lean -j 1 -DElab.async=false -o OUT.olean FILE.lean`. A file reads nothing but the modules that it imports. Many files end with `#print axioms` lines.

## Stored heads

The heads (`/-! .. -/`) of these texts name the program that wrote the file, its maker and the day. They are kept, because the compiled files hold them.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 224,122 files 47,728 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
