# Seven equations with one solution over a box (input 3)

`bash make.sh MODULE OUT` writes the Lean text of one module to `OUT/<its path>.lean`. `bash make_many.sh NAMES OUT LANES` does it for many at once (`NAMES`: a file with module names, or the word `all`). The folder writes the 5,819 modules `HoTMP1.Prod.*` with 145,500 certificates: 1.3 GB as texts, 27 MB here.

## What such a file says

Seven equations in seven complex unknowns (sigma, u and five unknowns of a chart) depend on three real parameters rho2, rho3 and s. There are seven variants of them, named `B`, `C`, `D1_12`, `D1_13`, `D2_12`, `D2_13` and `Ewu` (`data` of the variants: `program/systems.json`). A batch `B<n>` holds 100 certificates `c0` to `c99`, each for one variant and one box of the parameters, in four modules:

* `HoTMP1.Prod.CertB<n>V1`: the middle and the half widths of the box (`c<i>_pc`, `c<i>_h`, in units of 2^-64), a point near the solution (`c<i>_x0`), an approximate inverse (`c<i>_y0`) and radii (`c<i>_rR`, `c<i>_rI`). From the first four Lean works out polynomials in the parameters itself. Theorem `c<i>_root`: at every point of the box there is a solution whose seven unknowns lie within the radii of these polynomials, and only one.
* `HoTMP1.Prod.SlotB<n>V1`: ranges (`c<i>_hs`) for nine or ten quantities at this solution: 1/u, e, d35, d12, d13, d23, sigma, u and one or two that must not be zero or must have a positive real part. `c<i>_single` joins them with the theorem above to one certificate, if two facts about the equations are given.
* `HoTMP1.Prod.FinB<n>V1`: `c<i>_final`, the same with the two facts put in, and what the next files ask of its box and its ranges.
* `HoTMP1.Prod.RealB<n>V1`: theorem `c<i>_real`: the certificate realizes its record (box, ranges) in the sense of `M1LA.RealizesN`.

The modules `F2RKP.*` and `ISOH.*` read them.

## How a text is made

`data/cells_<k>.xz` holds the records of 60 batches, `data/batches.tsv` the place of each batch. Stored for a certificate are the box, its names, a start of 8 bits for every number of the solution, the radii, the half widths of the ranges and small differences of their middles; 190 bytes on the average. The rest is worked out again (`program/cells.py`):

* the solution at the middle of the box by Newton's method from the start, in whole numbers of 256 binary places (`numbers_.py`), rounded to doubles; for 33,304 certificates the file of the proof has a neighbouring double in some places, and the table says how many steps away;
* the approximate inverse: the derivatives of the equations there, by differences with 40 digits, rounded to doubles, inverted, every number cut to 20 binary digits;
* the middles of the ranges out of the solution.

`program/printer.py` writes the four texts of a batch. It is the program that wrote the files of the proof; only a name in its first comment was taken out. The radii and the half widths come from the search for these certificates and are stored as they were found. Lean checks everything.

## New sums (neutral head lines)

Each certificate has a comment line `-- cid ..`. In the files of the proof it named the place on our disks from which the record came; here it is a neutral head line with the batch and the number of the certificate. These lines are comments; nothing else is different. So the texts have other sums than in the list of the Lean sources: `data/new_sums.tsv.xz` gives for every module the old sum and the new one. A text is written only with its new sum; otherwise the program says so and ends with code 3.

## No processor counts

The inverse was made by numpy, on two kinds of machines whose last digits differ. After the cut to 20 digits the difference still shows in very small numbers, so the record names the kind (`s` for 62,140 certificates, `h` for 83,360), and `small_inverse_v2.py` goes through the steps of both one by one. numpy itself is not needed.

## What it needs

Python 3.13 or later with the package `mpmath` (tried: 3.13.5 and 3.14.4, mpmath 1.3.0). Older versions of Python 3 have no `math.fma`; the program then takes exact fractions, which is slower and was not tried here. `PYTHON=/path/to/python3 bash make.sh ..` chooses the Python. The program reads nothing but this folder (`INPUTS.tsv`: none).

## Time

A module takes one to two seconds, a batch as long as one of its modules. All 5,819 together: 16 minutes of processor time, 21 seconds with 48 processes.

## Code of others

`program/small_inverse_v2.py` follows the steps of OpenBLAS and carries its notice (BSD 3-Clause) at the top.

## Versions

Lean 4.35.0 and Mathlib as for the whole proof. Lean reads no other file while it compiles these modules.

## Compared

The finished folder wrote every one of the 5,819 modules (`make_many.sh all`) in a Debian 13 with nothing but this folder, without a network, with its own Python 3.13: 5,819 of 5,819 have the new sum. With the old comment lines put back, the texts printed from the same tables have the sums of the list of the Lean sources: 5,819 of 5,819.

## What does not repeat

The head comments name the program that wrote the file first and its maker; they are stored in the compiled files and were left as they are.
