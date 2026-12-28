# Tubes of the neck, each written from its box

One program writes four families of inputs 24 to 27 (one of them serves input 33 too): 79,854 Lean files. Each file is a function of one line of `data/files.tsv`: a box of the three parameters and the names of the solutions that it treats.

| family | files | solutions |
|---|---|---|
| `PKS` | 34,578 | strip of the neck beside e = 0, fourteen solutions near a corner |
| `PKHL` | 14,030 | lower neck, the four near solutions |
| `PKIL` | 18,674 | lower neck, the eight large solutions, in inverse unknowns |
| `NTO` | 12,572 | lower neck, the other solutions, over whole cells |

The files come in pairs. The first one holds, for one box, a certificate for the unknowns that all solutions share and one for each solution: a centre (polynomial of degree 6 or 8 in the three parameters), an approximate inverse of the derivative (degree 3 or 5) and radii, as whole numbers in units of 2^-64. The kernel checks each certificate, that the packed tube contains it, and that the exclusion test of the kind holds on the whole tube. The second file (ending `Facts`) states in `dep_facts` what follows: over the whole box exactly one solution of the equations lies in each tube, and the conditions that rule out an end of a curve there hold on it.

## How it is called

    bash make.sh PKHL.H1000L0 OUT          one module (and its partner)
    bash make_all.sh OUT 64 [LIST]         all of them, or those of a list, with 64 processes
    bash make_all.sh - 64 [LIST]           writes nothing, prints module and SHA-256 of each text

The folder needs nothing from outside. It needs a C compiler and `python3` with `numpy` 2.5.3 and `sympy`; with `python-flint` it is faster (tried: Python 3.14.4 and 3.13.5, python-flint 0.9.0, sympy 1.14.0). `PYTHON` names another interpreter. About a second of processor time for each solution, and some ten seconds at the start of each kind.

* `program/write_tubes.py` reads the line, finds the solutions at the centre of the box, asks for certificate and exclusion, and writes the two texts. Its head says how the start is found for each kind.
* `program/pk2fast_v3.py`, `pk2_*.py`, `pk2k_v3.c`: the certificate: Newton's method at the centre and at 729 or 1,331 nodes, a fit of the polynomials, rounding, and the exact test in the same whole numbers as in Lean.
* `program/pkchart_v3.py`, `pkchart_v4.py`: a chart, the common part, and the exclusion test (exact twin of the test in Lean); `charts_*.py`, `prog_*.py`, `ln_*.py`, `fam_*.py`, `n*_*.py`, `ck_*.py`: the equations of the charts as straight-line programs.
* `program/leaf_gen_v2.py`, `leaf_gen_v4.py`: the text.
* `program/nt_lib_v10.py`, `openval_nt_v1.py`, `gen_ln_lnp_v10oe.py`: the solutions at one mass and the way from there to a given box.
* `data/files.tsv`: module, kind, box, part of the box, names of the solutions, chart of each solution (cells only), form of the last digits.
* `data/starts_large_solutions.json`: the eight large solutions at 1,445 centres; `data/solutions_at_one_mass.json`, `data/names_of_corner_solutions.json`: all solutions at one mass and their names; `data/nodes_second_exclusion.json`: the nodes of one exclusion test.

## The last digits

The fitted polynomials are floating-point numbers, and their last digits hang on the processor: the library behind numpy (OpenBLAS) chooses its kernels by the processor and cuts products by the size of the second-level cache. The files were made on machines of three kinds. On an AMD processor with AVX-512 (Zen 4) all three forms come out, with one thread; `make.sh` and `make_all.sh` set what is needed (`settings.sh`), the last column of `data/files.tsv` says which file has which form:

| form | pairs of files | setting |
|---|---|---|
| `amd512` | 30,623 | `OPENBLAS_CORETYPE=SkylakeX` |
| `intel512` | 3,484 | `OPENBLAS_CORETYPE=SkylakeX OPENBLAS_L2_SIZE=2048` |
| `avx2` | 5,820 | `OPENBLAS_CORETYPE=Haswell OPENBLAS_L2_SIZE=512 NPY_DISABLE_CPU_FEATURES=X86_V4,AVX512_ICL,AVX512_SPR` |

On an Intel processor with AVX-512 the files of the form `amd512` come out with other last digits (81 of 81 names drawn by lot); those of the two other forms are the published ones (40 of 40).

This folder needs a processor with AVX-512. On a processor without it a call ends inside a step ("Illegal instruction") and writes nothing. With another version of numpy the last digits may differ. The files `K1RB.*.KP<n>`, `SM1R.*.KP<n>`, `PRST.*.KP<n>`, `LC2P.OL.*` and `CellUnion1.OL.K*c`, which stand in other folders, compare numbers with the files of this one and fit only their published bytes (tried over the digits of a processor without AVX-512: all failed). So for the published bytes of all files this folder has to be written on an AMD processor with AVX-512.

All 79,854 files were written again with this program and held against the SHA-256 of the texts that the proof was compiled from: 79,854 of 79,854 are the same byte for byte (AMD Zen 4, Python 3.14.4 with the C library glibc 2.43, numpy 2.5.3). A changed digit in a box gives another text.

The length, the square root and the cube root of a number end in another digit now and then on systems whose C library is built for processors with fused multiply-add (as on the machines of the first run) than on ordinary systems. `make.sh` therefore compiles `program/same_digits.c` and lays it in front of the library for Python; it computes them as the first kind does. With it a plain Debian 13 with its own Python 3.13.5 (glibc 2.41, no network) wrote all 79,854 files with the folder as it stands here, all of them the same byte for byte, in half an hour with 192 processes.

## Compiling

Lean 4.35.0, one thread, `-DElab.async=false`, the folder of the texts as root. The files read no data and start no program while Lean compiles them.

## Stored heads

The comments `/-! .. -/` are part of the compiled files. They name the box, the solutions, and by their short names the program that wrote the text and its maker; the program prints them as they were.
