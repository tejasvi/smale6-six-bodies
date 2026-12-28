# Cover of a thin slab: the first chart, as texts

These are texts, not a program: 18,385 Lean files of input 3, out of the package `RCRK1S1R3`. `texts.list.zst` names them, `MAP.tsv` says what each kind states, and
each text has its SHA-256 in the list of the Lean sources. The cells of the same slab in the second chart, 133,648 files of the package `RCRK1S1ZW`, are written by the program in the folder
`thin-slab-cells-in-the-second-chart`.

## What the files prove together

At one end of the curves a chart has a small unknown, sg. The slab is the set of points with |sg| at most 1/32 where the mass
ratio r23 = m2/m3 differs from 1 + r13, r13 = m1/m3, by less than |sg^2 xi3|^2, for r13 from 1/20 to 20 and given signs of three unknowns. The statement of the
slab, R3, says of a point that the last equation of the end has no solution there with positive factors. The slab is cut into 4,400 pieces: 275 ranges of r13, the four quadrants of
sg, two signs of a square root and two choices of a cube root (`qPj1PMs100`: sign, choice, quadrant, range).

`A1..`: at every point of a piece the unknown tau lies in one of three discs. `CertP..`: kernel checks over parts of the leaves of
a cover that a search had found; `LR..`: at a point whose data lie in such a leaf R3 holds; `PJ..`: for each of the three discs, every point of the
piece lies in such a leaf; `PC..`: the whole piece, at the point or at its mirror point. `SEG..` and `CoverTop` join the pieces to `coverRC`.

All checks are Taylor models with whole numbers as coefficients, and Lean's kernel evaluates them (`by decide +kernel`). The pieces and
the literals come from programs that worked in floating point first; nothing of the proof rests on those.

## Size

1.5 GB plain, 43 MB packed in the order of the names with a long window (all files, not a sample).

## Compiling

Lean 4.35.0 with `--threads=1 -DElab.async=false`. Seconds on one processor, and memory, as measured on some files of each kind:
`A1` 28 to 37 s and 9 GB, `CertP` 34 to 41 s and 8 GB, `LR`, `PJ` and `PC` below a minute, `CoverTop` 149 s and 74 GB. The files read no data file.

## What was compared

Every one of the texts was read out of its pack and has the sum of the list.

## What does not repeat

The head comments name the programs that wrote the files and their makers; they are stored in the compiled files and stay as they are.
