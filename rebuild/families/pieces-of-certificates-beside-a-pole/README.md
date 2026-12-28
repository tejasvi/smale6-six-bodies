# Pieces of certificates beside a pole

35,657 Lean files of the packages `PCOY..`, a part of input 3. The program writes every one of them again byte for byte. It keeps the texts without their longest numbers and computes these numbers again from the certificates that stand in the same texts: 3.8 GB of texts out of 100 MB.

## What the files say

A pole certificate describes one root of the equations over one box of three parameters, near a pole of the chart: the box, start values of the root and of an approximate inverse of the matrix, and radii. It stands in a module of the common library (`MixTMCert..`). A root has two lifts, and both have to be excluded over the whole box. Where the tests do not reach that at once, the box is halved until they hold on every piece. Every piece gets a certificate of its own, so that the numbers are sharp on it.

| file | what it holds |
|---|---|
| `<certificate>_b` | the certificate with wider radii (`wR`, `wI`), and the kernel check that it is still a certificate (`hcP`, `le`) |
| `<certificate>_p<number>` | one piece: its own certificate (`pc`, `h`, `x0`, `y0`, `rR`, `rI`), the check that its tube lies inside the wide one (`ck`), the list `L` with the check that the eleven quantities of the tests lie in it (`hin`), trees of tests for both signs of d12, and the theorem `leaf`: `LeafBV` for this piece, which says that no point of the piece belongs to a lift that is left |
| `.._p<number>_d` | for pieces with large trees: the certificate of the piece, `L` and the environments, as definitions |
| `.._p<number>_t<number>` | for the same pieces: parts of the trees, each one a kernel check (`chkU`, `decide +kernel`) |

The files `PCOC..`, `DSgn..C` and `PCWW..C` put the pieces of a certificate together (`leafBV_wide`) and give the statement that both lifts are excluded over the whole box. They are not in this folder.

## What the program does

`bash make.sh MODULE OUT` writes the text of MODULE to `OUT/<path>.lean`. It reads nothing outside of this folder.

    python3 -I -B program/write.py --all OUT LANES     all files
    python3 -I -B program/write.py --sums LANES        only the SHA-256 of every text
    python3 -I -B program/write.py --list              the names

The list `L` makes up nine tenths of such a text (up to half a million characters) and follows from the certificate of the piece. `data/texts_<number>.xz` keeps every text with the mark `@L` in the place of its list: a line with the name and the number of lines, then the lines. `program/write.py` reads the certificate out of the lines above the mark and computes the list:

1. Newton steps on Taylor polynomials with integer coefficients give the root and the inverse matrix over the box (`program/rows.py`);
2. the eleven quantities of the tests are formed from them, with a bound for every rounding (`program/packed.py`);
3. each polynomial is packed into one integer, as the Lean library does it (`program/taylor.py`).

These three files and `data/rows_pole_chart.json` are the same as in the folder `certificates-with-packed-numbers`, which writes the certificates of whole roots. Everything is integer arithmetic, so the bytes do not depend on the machine, the processor or the version of Python.

Nothing in a list has to be believed: `hin` compares it with the certificate in the kernel.

## What was compared

All 35,657 texts were written by this folder and compared with ours by SHA-256, twice: once with the integers of FLINT, once with Python's own integers on a plain Debian 13 (Python 3.13.5). Every one is the same byte for byte, both times.

## What is not here

The trees of tests were found by a search in many steps; they are kept as they are. 147 files of these packages (142 of `PCOYDSgnM<number>`, 5 of `PCOYPCWW<number>`) go out as texts with the other files of their packages; the names of the files that this folder writes stand in `names/`.

## Versions and time

Python 3.11 or later with its standard library, nothing else. A list takes one to two seconds, a file without a list a few thousandths. With `LONG_INTEGERS=flint` in front of the command the program takes the long integers of the library FLINT (python-flint) in place of Python's own: the same digits in a fraction of the time.

Lean 4.35.0, Mathlib at commit 56a005855ea1. Option: `-DElab.async=false`. The files read nothing but their imports and start no program.

## Stored heads

The head comments (`/-! .. -/`) name the program that wrote the file and the short name of its maker. They are part of the compiled file and stay as they are.
