# Sides of seam tubes, closed by certificates on parts of the box (input 3)

`bash make.sh MODULE OUT` writes the Lean text of one module to `OUT/<its path>.lean`, byte for byte the file of the proof. `bash make_many.sh NAMES OUT LANES` does it for many at once (`NAMES`: a file with module names, or the word `all`). The folder writes 13,663 modules of fourteen packages. As texts they take 13.7 GB; the tables here take 30 MB.

## What a file says

A finished tube (a namespace `PK2.<tube>` in a module `SMT.c<class>..`, folder tubes-of-the-slice) says that over a box of three real parameters s, c, x the six equations of a chart have exactly one solution inside stated rectangles around six centres. An end of a curve of solutions can have its block, the leading part of four of the six bodies, at such a solution. Side A of the tube is the set of the blocks of its solutions with s > 0, side B the set of their images under the change of sign of all differences (`zdX`, last argument `false` or `true`); where the box reaches down to x <= 0, only the solutions with x > 0 count (`zdXP`).

`<P>.MS.<tube>` closes one side of one tube, in 199 files both sides. Where one test over the whole box is too weak, the box is halved until a test passes on every part: 1 to 256 parts, 62,597 in all. The name of a part is its way of halvings: `s`, `c`, `x` for the parameter, `0` and `1` for the lower and the upper half. A file holds for every part

* a certificate of its own, sharper than that of the tube (namespace `PK2.<..><tube>_<part>`): six centres, polynomials of degree 8 in the parameters, an approximate inverse, radii; theorem `tube`: at every point of the part there is one solution inside the rectangles, and only one; theorem `loc`: it lies in smaller ones;
* the same centres as lists of whole numbers (`T8_<i>`, and `T_<i>` cut to degree 6 with wider radii), and the differences to the centres of the finished tube (`dls_<i>`); `cut_<i>` and `pass_<i>` show with them that the solution of the finished tube is the one of the new certificate;
* a tree of cuts (`treeA_<i>`, `treeB_<i>`) with one test in whole numbers for each of its leaves (`LA<i>_<n>`, `LB<i>_<n>`), 1,633,506 in all, evaluated by the kernel. The simplest leaf shows that a ratio of two masses of the block is not a positive real number; the others are tests on the end equations, that certain terms stay in a cone or in a half plane. The tests and the proofs of what they give stand in the modules `E1L2.SeamS`, `Y2SE`, `Y2SF`, `Y2SS`, `Y2SW`.

The theorem of a side, `sideA` or `sideB`, is `RLF1.LeafCloseDXrG T0 Z k` for every T0 >= 0, where Z is the side and k the sign class of the tube. In words: for every end of a curve of solutions whose block lies in Z and has the class k, with outer masses such that 19 m0 <= m4, the condition `GBR9.Red9At` holds, which leads from the positive masses and other facts about the end to a contradiction. So no end with these facts has its block in Z. Nothing is asked of the size of m0 + m4 (T0 may be 0). Ends of three kinds are left out and are treated in other files: `CBG1.AnyIso`, `Rc0cR1.MonoACond`, `GBCore.MonoAt`.

The packages differ in the leaves and in the names of the library modules, not in what they say. `E1L2SR.MC.<tube>_<part>` (1,144 modules) is one certificate alone; the files `E1L2SW.MS.*` import them and hold no certificates themselves.

## What the program does

`data/sides.jsonl.xz` holds one line a module: the module (`m`), its edition (`e`, the words of the text that hang on it stand in `data/editions.json`), the kind of the last digits (`k`, see below), the group of the finished tube (`v`); the finished tube (`p`: kind, edition, chart, middle and half widths of the box as fractions, the root found in the middle with all its digits, four degrees), as in the tables of tubes-of-the-slice; the registers of the exponents (`g`); and for every side (`t`) its parts: the halvings, the four degrees of the certificate, the kit of the leaves, a mark, the tree of cuts in the order of a walk (`n0`, `n1`, `n2` = a cut along s, c, x, else the code of a leaf; a long code carries the numbers of a half plane). A module with a single certificate has `c` in place of `t`; `d` marks the modules that write the differences in a second notation; `w` is explained below. The trees were found by a search, here they are data.

`program/sides.py` makes the certificate of the finished tube again, reads from it the value in the middle of a part, and from there `kit/part_kernel.py` makes the certificate of the part: the solution at a set of nodes by Newton's method, a fit of the centres, one correction with the residual in exact arithmetic, the inverse, the radii, the test in whole numbers (`pk2k_v1.c`). Then it works out the lists, the differences and the text. No search is left. A text is written only if its SHA-256 is the one in `data/sums.tsv.xz`; otherwise the program says so and ends with code 3.

## The same bytes on every processor

The certificates are made with floating point, and the files were written on several kinds of processors, whose last digits differ in four places: the constant matrices of the fit, the length of the blocks in which long products are added up, the steps in which small linear systems are solved, and the product of complex arrays. All four are fixed here (`kit/digits.py`, `product.c`, `fixed_solve.c`, `equations.c`), and `k` in the table names the kind: a letter (`a`, `b` with AVX-512, AMD and Intel; `c`, `d` without), 1 or 0 for the correction in exact arithmetic, and the way to the nodes: 2 or 8 steps from the middle of a part to its edge, or 0, every node started from the centres of the finished tube (packages C127GY and C127GV). For the powers in these start values numpy called a library that rounds some of them the wrong way; the program rounds rightly, and in 129 modules `w` says for which powers one unit in the last place has to be added or taken off to have the first numbers again. Nothing has to be set, and the bytes do not hang on the processor.

## What it needs

Python 3 with numpy (used: 3.13 and 3.14 with numpy 2.5.3) and a C compiler (`cc`, or `CC=clang bash make.sh ..`) for the four files that `make.sh` compiles at the first call. They are made for the machine on which it runs: if the folder moves to another one, delete `program/kit/*.so` first. `PYTHON=/path/to/python3 bash make.sh ..` chooses the Python. One thread a process. The program reads nothing but this folder (`INPUTS.tsv`: none).

## Time

On a free core a part takes about a quarter of a second, the start two seconds; half of the modules have two parts or one, the largest has 256. All 13,663 modules at once took 15 minutes with 60 processes on a busy machine; they do not depend on each other.

## Versions

Lean 4.35.0 and Mathlib as for the whole proof. Lean reads no other file while it compiles these modules.

## Compared

The finished folder wrote every one of the 13,663 modules (`make_many.sh all`), and the SHA-256 of every written file is the one in the list of the Lean sources: 13,663 of 13,663. In an empty Debian 13 with nothing but this folder, its own compiler and Python 3.13, without a network, 238 modules by lot from all fourteen packages, the rare forms among them, were made by `make.sh`: 238 of 238 the same; and the same 238 once more with everything, numpy, its library, the C files of this folder and the C library, as on a processor without AVX and without the fused step: 238 of 238.

## What does not repeat

The head comments name the program that wrote the file first and its maker; they are stored in the compiled files and were left as they are.
