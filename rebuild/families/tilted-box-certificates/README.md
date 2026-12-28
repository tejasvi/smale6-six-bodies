# Certificates on tilted boxes, one file each (program)

`bash make.sh MODULE OUT` writes the Lean text of one module E1L2KC.<space>.<root>... to OUT/<its path>.lean, byte for byte the text that we compiled. names/program.zst lists the 103655 modules E1L2KC, names/rtkc.zst 880 of the modules RTKC.KT and RTKC.KG.

**What such a file says.** Its theorem `kw` says for one certificate of a fold root that every block of it and its sign partners lie in `HDFIN.KW`, the set that the closing file of the row (FPK.KR.*, at t = 0 T0RC.C.*) asks for. The theorem has one premise, `hEq`: the ends of one special kind (`GBRest.EqCubesReg`, equal cubes) are dealt with; other files prove that. Lean checks it with its kernel on a tree of tilted boxes for both sides, S and N. The files RTKC.KT and RTKC.KG say the same for certificates of the outer part.

**How the text is made.**
1. data/lines holds one line for each certificate: 432 whole numbers at scale 2^-64, the polynomials of its six unknowns, and its place.
2. A search program covers each side with boxes and prints one row (C++, program/engines, 15 editions). `ex`, `ey` and `pl` are searches in Python with exact numbers (program/text/ex_1, ey_1, pl_1).
3. A text maker writes the two rows as a Lean file (Python, program/text).
program/tilt.py holds the settings of every search and the order of the tries. data/recipes.tsv.zst names for each module the first 16 digits of the checksum of its text and its recipe: search / text maker / kind of processor / word length. A name like t4+mgn=1.15 is the search t4 with one more option. Every line has one recipe, the one that gave the text when all files were written again. make.sh never writes a text with another checksum; it says so and ends with a fault.

**Two kinds of processor.** An engine built for AVX-512 (`v4`) and one built for AVX2 (`v3`) round differently in the last digits, so each file needs the kind with which it was searched; its line in data/recipes.tsv.zst names it. 71952 lines name `v4`: these files need a processor with AVX-512, on another one the program writes nothing for them and says so. The other 32583 files come out on every x86-64 processor with AVX2, FMA and BMI2 (since about 2013).

**Versions.** gcc and g++ (any version from 11 on should do; tried: 14.2.0 and 15.2.0), Python 3 and zstd, no other package. The last digits of a search depend on the compiler and on the C library: built from the C++ sources by g++ 14.3, three of eight files had our checksum, by g++ 15.2.0 all eight. So program/engines/asm.tar.xz holds the assembler text that g++ 15.2.0 (package g++-15 15.2.0-16ubuntu1 of Ubuntu 26.04) wrote from the sources beside it with the options in program/engines.tsv, and program/engines/fixed_digits.c, with the four files that it reads, the seven library functions whose last digits differ between versions; your gcc only assembles and links. make.sh does that at the first use of an engine, into OUT/.engines. For many files use one OUT, or name a folder in TILT_ENGINES, and run as many make.sh side by side as there are processors.

**Time.** One thread and less than 100 MB of memory (40 to 46 MB in three measured cases). Processor time was measured for 49058 files: half of them took 10 seconds or less, nine of ten 103 seconds or less, the longest 104 minutes. data/slow.tsv names the 1213 files that took more than 400 seconds, with their time.

**How far this was tested.** All 104535 files were written again with these programs and held against the checksum of our text: every one has it. Files whose text did not come out are not in this folder; they lie among the texts.

**What Lean reads while it compiles such a file.** Nothing but its imports.

**Code of others.** Two files in program/engines, each with its notice at the top: exp2_arm.c (exp2, from Arm's Optimized Routines, MIT license) and cube_root_glibc.c (cbrt, from the GNU C Library 2.43, LGPL-2.1-or-later). same_digits.c and complex_steps.c (hypot, cabs, csqrt, complex product and quotient) were written for this release from published formulas.
