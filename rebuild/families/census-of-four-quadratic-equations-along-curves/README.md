# Census of four quadratic equations along curves

This folder writes the whole package `CN1CAP`: 25,494 Lean files, below statement 33 of the 39 (`D3ASM1.LastThmR23`). As texts they are 4 GB; here they are one program and 3.5 MB of tables. It is the sister of the folder `census-of-four-quadratic-equations-over-root-cells` (package `RWKB4T`) and uses the same search.

## What the files say

Four masses are given, 1 and three positive numbers ρ = (ρ₀, ρ₁, ρ₂), and for each pair i j a cube root of unity z_ij. The system is

    y_i² = Σ_{j ≠ i} z_ij m_j y_j        (i = 0 .. 3, y complex, not 0),        g(y) = Σ m_i y_i³.

After a change of the unknowns only two of the six z_ij can differ from 1, a and b, and five *classes* are left: 11 = (1, 1), 1w = (1, ω), w1 = (ω, 1), ww = (ω, ω), ww2 = (ω, ω²).

The boxes of this package lie along pieces of curves in the space of ρ at which g comes to zero at a solution, so on many of them g cannot be kept away from zero for every solution. What the files prove is that only one solution, at most two, is concerned:

| files | number | what one file says |
|---|---|---|
| `CN1CAP.<piece>.C<class>.L<k>` | 16,762 | a certificate: for one class and one small box of ρ truncated Taylor series for all solutions and for approximate inverses, and radii. The kernel's test (`certT`, `certTE`, `certTEL`) answers yes: every solution over the box lies in one of the small boxes of the list, and g is not zero there; in 11,599 of the files one box of the list (in 22 of them two) is left out of the second statement, the *escaper* |
| `CN1CAP.<piece>.W<class>` | 8,732 | for every certificate of the piece the statement that it gives for all ρ with positive entries in its box: `ClassCensusAllT`, g(y) ≠ 0 for every solution y ≠ 0, or `EscNGTg`, every solution y ≠ 0 with g(y) = 0 lies in the box of the escaper |

## How to call it

```
bash make.sh CN1CAP.PZP062S12c0017.Cww.L0 OUT     # one file, some seconds
bash make.sh --all OUT [N]                        # all files, N processes side by side (else one for each processor)
bash make.sh --sums [N]                           # writes nothing, prints the SHA-256 of every text
```

It needs Python 3.13 or later with numpy and mpmath, `zstd`, and an x86 processor with AVX2. It reads nothing outside this folder (`INPUTS.tsv`: none). One certificate takes about a second, all files together four hours of one processor.

## How a text is made

`data/certificates.tsv` holds for each of 16,740 certificates the box of ρ (whole numbers in units of 2^-40), the degree of the series (4 or 6) and the kind of processor on which it was made; nothing else. The program finds all 14 or 15 solutions at the centre to 60 digits, computes the series and the inverses in double precision, and the radii, all rounded to whole numbers in units of 2^-80.

The last digits hang on the order in which numpy's linear algebra adds and multiplies, and that differs with the processor. The files were made on three kinds: a = AMD with AVX-512 (839), b = Intel with AVX-512 (3,415), c = AMD without it (12,486). `program/steps.py` writes all these steps out in a fixed order for each kind, also the ones of the search that follows paths to the first approximate solutions. The program calls the linear algebra library nowhere, so it gives the same bytes whatever version of the library is there, without any setting and without AVX-512. The order is that of OpenBLAS, whose licence stands in `program/OPENBLAS_LICENSE.txt`.

The 8,732 files `W` and the 22 certificates with two escapers stand as they are in `data/small_texts.zst`.

## Versions

Python 3.14.4, numpy 2.5.3, mpmath 1.3.0. Lean 4.35.0, Mathlib at commit 56a005855ea1. While Lean compiles such a file it reads only the files that it imports and starts no other program.

## Same bytes

All 25,494 texts were written with this program from these tables, and each has the published SHA-256 sum.

The heads of the files name the programs and makers that wrote them first; these short names have no other meaning. They stay because Lean keeps such a head inside the compiled file.
