# Code and methods of others in this release

Everything here was written for this proof unless this page says otherwise. The programs repeat numbers that were first computed with common libraries, down to the last digit, so some files follow the order of the steps of a library, and a few hold steps or whole files of one. `FILES.tsv` names every such file; its last column names the archive for those that do not lie in the repository. The licence texts lie in `licences/`.

Our own programs stand under the licence of the release (`LICENSE`). A file that `FILES.tsv` names stands under that licence as far as it is ours, and under the licence of its source for what follows or comes from it.

## What is contained

| source | licence | what of it is here | text |
|---|---|---|---|
| OpenBLAS 0.3.3x, with parts of GotoBLAS2 | BSD (three and two clauses) | the order of the operations of its small matrix products, eliminations and triangular systems, written again in C, C++ or Python; no compiled code | `OpenBLAS.txt`, `GotoBLAS2_in_OpenBLAS.txt` |
| LAPACK, as OpenBLAS brings it | BSD, three clauses | the order of the steps of a few routines (elimination, eigenvalues of small matrices, least squares) | `LAPACK.txt` |
| numpy 2.5.3 | BSD, three clauses | the order of the steps for products, quotients, powers and absolute values of complex numbers in arrays, and for sums | `numpy.txt` |
| pocketfft, as numpy brings it | BSD, three clauses | the order of the steps of short Fourier transforms | `pocketfft.txt` |
| mpmath 1.3.0 | BSD, three clauses | the whole package, in the folders that `FILES.tsv` names; in one folder the steps of its numbers and linear systems, written again in C++ | `mpmath.txt` |
| Arm Optimized Routines | MIT (or Apache 2.0 with the LLVM exception) | the function exp2 with its table, a file of its own | `Arm_Optimized_Routines.txt` |
| CPython 3.12 to 3.14 | PSF licence, version 2 | the order of the steps of `sum()`, of `math.hypot`, and of the quotient, the power, the logarithm and the square root of complex numbers, and the place of a number in a set, written again in Python, C or C++ for single numbers; no file of CPython | `CPython.txt` |
| GNU C Library 2.41 to 2.43 | LGPL, version 2.1 or later | single functions (length, square root, cube root, logarithm and power of numbers, sine, cosine, arctangent) and their number tables, in files of their own that carry the original copyright lines and say where they were taken from and what was changed | `LGPL-2.1.txt` |
| LZMA SDK by Igor Pavlov (7-zip.org/sdk.html) | public domain | one step of a range coder (`RangeEnc_ShiftLow`), in programs that pack and unpack our numbers | none needed |
| libzpaq by Matt Mahoney (mattmahoney.net/zpaq) | public domain | the steps of the coder `Encoder::encode`, `Decoder::decode`, in programs that pack and unpack our numbers | none needed |
| Lean 4 | Apache 2.0 | C texts that the compiler of Lean wrote out of modules of this proof; they may hold specialised copies of functions of the library of Lean | `Apache-2.0_Lean4_and_Mathlib.txt` |
| GCC 15.2 (its C++ library) | GPL, version 3, with the Runtime Library Exception | assembler texts that the compiler wrote out of our own C++ sources; the exception allows to pass them on | `GCC_Runtime_Library_Exception.txt`, `GPL-3.txt` |

The files that stand under the LGPL are read or compiled together with ours and can be exchanged for a changed version by anybody: each is one source file with a plain interface, and the programs around it are here as sources too.

No compiled program is part of the release.

## What the programs and the proof need but this release does not contain

Lean 4 and Mathlib (Apache 2.0); Python (PSF licence); numpy (BSD), mpmath (BSD), sympy (BSD), python-flint (MIT) with FLINT (LGPL), where a folder names them; GMP (LGPL or GPL) for the programs that compute with long whole numbers; a C or C++ compiler; zstd and xz. Each reader takes these from their own sources.

## Published methods

These are written out of the papers, in our own words:

* the length of a complex number with a small error: C. F. Borges, *An Improved Algorithm for hypot(a,b)*, arXiv:1904.09481 (2019);
* the square root of a complex number z = x + iy: with t = sqrt((|z| + |x|) / 2) and w = |y| / (2t) it is t + iw or w + it, by the sign of x, with the sign of y (the half-angle formula);
* the quotient of two complex numbers: R. L. Smith, *Algorithm 116: Complex division*, Communications of the ACM 5 (1962), 435;
* the sum with a running correction: A. Neumaier, *Rundungsfehleranalyse einiger Verfahren zur Summation endlicher Summen*, Zeitschrift für Angewandte Mathematik und Mechanik 54 (1974), 39-51;
* sums of a few numbers whose lost parts are kept: N. J. Higham, *The accuracy of floating point summation*, SIAM Journal on Scientific Computing 14 (1993), 783-799; T. Ogita, S. M. Rump and S. Oishi, *Accurate sum and dot product*, the same journal 26 (2005), 1955-1988;
* the sum and the product of two numbers without error, in two parts: T. J. Dekker, *A floating-point technique for extending the available precision*, Numerische Mathematik 18 (1971), 224-242;
* the logarithm of a complex number: W. Kahan, *Branch cuts for complex elementary functions*, in: The State of the Art in Numerical Analysis, Oxford 1987, 165-211;
* the division of long whole numbers: D. E. Knuth, *The Art of Computer Programming*, volume 2, section 4.3.1, algorithm D;
* the fused multiply-add out of single steps: S. Boldo and G. Melquiond, *Emulation of a FMA and correctly rounded sums: proved algorithms using rounding to odd*, IEEE Transactions on Computers 57 (2008), 462-471;
* SHA-256: the standard FIPS 180-4;
* short hash functions and generators for tables and trial values, a few lines each: FNV-1a (G. Fowler, L. C. Noll, K.-P. Vo); G. Marsaglia, *Xorshift RNGs*, Journal of Statistical Software 8 (2003), number 14; the last steps of MurmurHash3 (A. Appleby, public domain).

## Where numbers stand in the place of a routine

Some of our numbers were first computed with vector routines of a maker of processors that numpy calls on certain machines. Nothing of these routines is here. The places where their results differed from those of the C library by one unit of the last digit stand as data beside the programs that need them.
