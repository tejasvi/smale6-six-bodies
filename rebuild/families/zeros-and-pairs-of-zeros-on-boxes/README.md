# Zeros and pairs of zeros on boxes

This folder writes 324,980 Lean files of the package `LBHPT`: the modules whose names end in `C<k>` (certificates of single zeros, up to 25 in a file) and in `P<n>` (the certificate of one pair of zeros). They are used in input 33. The other files of `LBHPT` (trees, kills, walls) are in the folder `trees-of-tubes-nodes-and-kills-as-texts`. 2,015 names of the same form are not written by the program and come as texts (last section).

## What the files say

The equations have ten complex unknowns `d0 .. d3, R01, R02, R03, R12, R13, R23` and three parameters, the masses `m1, m2, m3` (the first of the four masses is 1): `R_ij^3 (1 + d_i d_j)^2 = 1` for the six pairs, `d0 + m1 d1 + m2 d2 + m3 d3 = 0`, and three more equations that are sums of products `m_i d_i R_ij`. In the files the parameters are written as `m_k = rhoC_k / 2^64 * x_1^G_k1 x_2^G_k2 x_3^G_k3` with whole powers `G`, a box is a product of three intervals of `x`, and every unknown is a constant times a product of powers of `x` times a new unknown close to 1.

A *tree* is a region of the masses cut into boxes for one zero, or for a few zeros that belong together. On every box at the end of the tree stands a certificate.

| file | number | content |
|---|---|---|
| `<tree>.<zero>C<k>` | 91,721 | certificates of one zero on up to 25 boxes: `cert_ok : checkNK2 cert = true` for each |
| `<tree>.P<n>` | 233,259 | the certificate of a pair on box `n`: `cert_ok : checkP1 cert = true`, and `j_lt : cert.J < 10` |

What the first test gives (`NKDSharp.V2.checkNK2_sound`, predicate `NKDSharp.G.NKSound`): for every point of the box there is exactly one zero of the ten rewritten equations whose components lie within `rd / 2^64` of the printed polynomials of degree 6, in real and in imaginary part; and it lies even within `ell / 2^64`.

The second test is for two zeros that lie close together or meet inside of the box. Its twenty unknowns are the mean `c` of the two zeros, their direction `v` (one component is 1) and the square `D` of half their distance: the zeros are `c + h v` and `c - h v` with `h^2 = D`. The test gives (`NKDSharp.PR.NKSoundP`) exactly one solution of the twenty equations within `rd / 2^64` of the printed polynomials, for every point of the box. These functions stay regular where the two zeros meet.

Lean's kernel computes the tests with whole numbers. Nothing is taken on trust from the programs here.

## How to call it

```
bash make.sh LBHPT.CSPc241i40t.P57 OUT         # one file
bash make.sh --tree CLBc510i698 OUT            # all files of one tree
```

A file with 25 certificates takes about 2 seconds of one processor, a pair about 1 second, and the first call some 5 seconds more to compile the C programs. All files together are some 65 GB when packed; they take about 180 processor hours. The tables here are 440 MB.

It needs gcc with the GNU assembler of binutils 2.43 or later, the library GMP and its header (in Debian the package `libgmp-dev`), Python 3, zstd and, for the pairs, numpy. The assembler text `certificates_fused.s.zst` uses the directive `.base64`, which older assemblers do not read, nor does the clang of Debian 13. The files import library modules only. Lean reads no other file and starts no program.

## Where the numbers come from

* `data/trees.tsv`: one line a tree: where its table stands, the letters and the text forms of its files.
* `data/tables_<n>.zst`: the tables. For each file of zeros and each pair: the box as whole numbers over `2^64` and the start values of the unknowns at its centre with 17 digits. The boxes and start values were found by searches over many days; the searches are not in this folder, their result is the table.
* `program/numbers.c`: from a box and start values to a certificate. Newton's method carries the zero from the centre to 343 points of the box; polynomials of degree 6 are fitted, the inverse of the Jacobian is fitted by polynomials of degree 1, and the radii are tuned until the exact test, the same whole-number arithmetic as in Lean, accepts them. It also tests a pair and finds its radii.
* `program/certificates.c`: the longer program of the searches for the same certificates, with two more rules (next section).
* `program/pair.py`: the numbers of a pair, 512 points, with numpy.
* `program/text.py`, `program/table.py`, `program/write_certificates.py`: the text, the tables, the call. `program/run_all.py` is a test: it writes all files of many trees in memory and prints their sums (the files of zeros; with `KIND=P SETTING=a`, `b` or `d` the pairs of that setting).

## What repeats and what does not

Every one of the 324,980 files was written by this program out of these tables, and its SHA-256 is the one in the list of the Lean sources. The last digits depend on the order of all roundings, so these things matter:

* **Several builds.** The first letter of a zero in `data/trees.tsv` (or behind `with` in a table) says which program made its files:
  * `p`: `numbers.c`, no fused multiply-add. `s`: the same, but with another way from the centre to the points: the first step is predicted, and a step counts only when Newton's method moves it by less than 1 percent.
  * `y`: `certificates.c`, no fused multiply-add, with the true powers of the unknowns at the end `x_3 = 0` given beforehand.
  * `w`, `v`: a build of `certificates.c` in which the compiler had fused products and sums. Which product it fuses depends on the compiler, so that build is here as assembler text, `certificates_fused.s.zst`, written by GCC 15.2 from `certificates.c` with `-O2 -march=x86-64-v3`. It needs a processor with AVX2 and FMA. After a refusal `w` halves the powers of the unknowns, `v` sets them to 0.
* The digit behind the letter is the step rule, `1` or `0`: another way of Newton steps near a double zero.
* A `c` behind the digit: the table holds the centre itself, not start values. The start values of these 1,464 files are lost. The centre printed in a file leaves a few neighbouring double numbers for each unknown; the ones that give all printed numbers again were found by trying them all.
* **The C library.** Where it is built for processors with fused multiply-add (Ubuntu 26.04 in its x86-64-v3 form), `hypot`, `cabs` and `clog` end on another digit now and then than on ordinary systems, whatever its version. `program/library.c` has them in both forms, so the programs give the same files with either build (tested: glibc 2.43 of the first kind, 2.41 of the second). The other functions (`pow`, `exp`, `log`, `atan2`) come from the library of the machine; a much older one can differ in a last digit.
* **The division of complex numbers.** It comes from the library of the compiler, not from the C library: gcc 15.2 computes it with fused steps, gcc 14.2 of Debian 13 without them, and nine of ten files of zeros would end on other digits. `program/complex_steps.c` holds the steps, so the version of the compiler does not matter.
* **numpy, for the pairs.** Byte for byte with numpy 2.5.3 (OpenBLAS 0.3.34), under Python 3.13.5 and 3.14.4. The solver of linear equations cuts its work into blocks after the size of the second-level cache and chooses its kernels after the processor. The program sets three environment variables itself, by the letter: `a` and `b` AVX-512 kernels with 1024 KB and 512 KB of cache, `d` AVX2 kernels. For `a` and `b` the processor must have AVX-512; without it the program takes the AVX2 kernels, says so and ends with code 3. On Intel processors the library adds long sums in pieces of 128 terms whatever the settings say, on AMD processors with setting `a` in pieces of 256; `program/long_product.py` with `program/linear.c` takes the pieces of 256 by itself, so processors of both makers give the same files.
* The digit behind that letter is the rule of `pair.py` that was in use: `5`, `6` or `4`; its first lines describe them.

On other machines and versions the last digits differ. Then the numbers are another, equally good certificate, and the program has tested it exactly before it prints it. Lean accepted all six such files that were tried, written on an AMD processor without AVX-512, and the finished files directly above them hold unchanged (8 of 8).

`program/library.c` follows three files of the GNU C Library and is under its licence, LGPL-2.1-or-later (head of the file).

The first comment of each file names the programs that wrote it first by short names. These names have no other meaning. They stay because Lean keeps such a comment inside the compiled file.

## Texts

2,015 names in `names/texts.list.zst` come as texts, not from the program: 37 modules `TopC<k>` (parts of the top of a tree) and `Z1278S.S_PC2` (the side of a wall), which are no certificates; 1,434 pairs, 36 of them (`CEAc11066t`) turned from other pairs, the start values of the others lost; and 543 files of zeros with at least one certificate that the program does not give.
