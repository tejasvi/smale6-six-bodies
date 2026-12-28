## From the leaf to its records

`program/make_records.py LEAF OUT [PROCESSES]` makes the records of the start box of one leaf anew and writes them to `OUT/<box>/`: for each of its 120 solutions one record of numbers
(polynomials over the box, a matrix, radii and a few whole numbers), which the leaf in Lean then tests by itself. Where a solution needs smaller parts the box is halved for it; the index
`mr_<box>.json` says how, `p_<box>.json` holds the whole box and each `c_*.json` one part. Nothing is taken over but the start points and the halving; every record is computed anew.

**What it reads.** `data/records.xz` with `data/records.index.tsv` (leaf, box, place, length): one row a leaf with the index, the start points and two settings for each record.
The start points have to stay whole: rounded to nine digits none of 28 records came out the same. `program/kinds/`: the equations of each chart as straight-line programs.

**The two settings.** `track`: the continuation ran in C (`npg_ngfast_v1.c`) or in numpy. `avx512`: the record was made on a processor with AVX-512 or without. The program sets both by
itself and names the kernel of the linear algebra library, so the digits do not depend on the model of the processor (358 of 358 records of 58 machines with AVX-512, AMD and Intel, came out
the same on one AMD machine with the kernel `SkylakeX`). Records made without AVX-512 come out the same on every x86-64 processor with AVX2; the others need a processor with AVX-512; on another one the program says so and stops with code 3.

**Open places.** In 294 of the 22,410 boxes the index names places that this search had left open (`open`, `"complete": false`). It is written as it stood; what the leaf takes at
these places comes from the next step, from the records to the texts. In 134 boxes the records
hold 108 of the 120 solutions; the program writes them as they were.

**The helpers.** Two C files; the build line stands in the head of each. The last digits of the continuation depend on how the compiler joins multiplications and additions, so the assembler
text that our compiler wrote (gcc 15.2.0) lies beside each source: `gcc -shared -o libnpgng_v1.so npg_ngfast_v1.s -lm` and `gcc -shared -o libptmc1cf_v2.so ptmc1_cfast_v2.s` give our
machine code with any version. The folder that holds the two libraries goes into the variable `TUBE_HELPERS`.

**Versions.** Python 3.14.4 with its own C library (glibc 2.43), numpy 2.5.3 with its OpenBLAS 0.3.34, python-flint 0.9.0. Tried in a bare Debian 13 too (Python 3.13.5, glibc 2.41): the records
are the same in every number that the texts take; only the field `tails`, which no step reads, can have another last digit.

**Time.** 2 to 5 processor-seconds for a record of one to four solutions, some 200 for a whole box with the C continuation, up to 900 with numpy.
