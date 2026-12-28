# Bundles of certified tubes

Texts of the packages C7T and C7L: 27,757 bundles, 25,449 short forms of the same bundles, 127 small texts.

**What a text says.** The equations of a chart have N complex unknowns (6, 7, 12, 14 or 16) and three real parameters. A tube is a box of the parameters with a
centre polynomial for each unknown and radii. The theorem `tube` says that for every parameter of the box the equations have exactly one solution inside the radii, the
theorem `loc` that this solution lies inside smaller radii. The proof is a test in whole numbers that Lean's kernel evaluates (an interval form of Newton's method with
Taylor polynomials). A bundle holds one to ten tubes. In the short form the numbers and the test stand alone, so that the kernel can check them quickly.

**What the program does.** For each tube the tables give the chart, the box, the orders and ONE start value of the solution. `program/tube_texts.py` follows the solution to the
Chebyshev nodes of the box, fits the polynomials in double precision, rounds them to multiples of 2^-64, finds radii with the same whole-number test as the kernel
(`program/row_test.c`) and writes the text. All 249,591 tubes together need about 29 MB of tables.

    bash make.sh C7T.TPL3UB10570 OUT                                one text
    python3 program/tube_texts.py --all OUT 64                      all texts, 64 processes
    python3 program/tube_texts.py --all OUT 64 --sums LIST          nothing is kept, every text is held against LIST (module TAB SHA-256)

**Needed.** Python 3 (3.13.5 and 3.14.4 were tried), only its standard library, and a C compiler. No numpy, no network. About .55 processor seconds a bundle, 4.2 processor hours for
everything, less than 200 MB of memory a process.

**The same text byte for byte, on every processor.** The texts were first made with numpy on three kinds of processors, and the last digits of a matrix library depend on the
processor: in which pieces a long sum is added, which products are rounded alone. `program/numbers.c` does every such step (products, equations, Newton's method, inverses, linear
systems) in the order that belongs to each kind, with a fused multiply-add that is rounded once on every machine; `data/fit.xz` holds the constant matrices of the fit for each kind; the tables name the kind
of each bundle (a: 571, b: 11,408, c: 15,778 bundles). So nothing depends any more on the processor, on a library or on its version. Tried on AMD Zen 4 and Zen 5 and Intel Sapphire Rapids.
1,976 texts by lot also came out the same when the processor was told to hide its AVX instructions and its fused multiply-add, that is, with the steps that an old processor takes. Before the first text the program solves a few small
systems and holds the results against a sum in `data/words.json`; if a compiler changes the order of the operations, it says so and stops with code 3.

**Data.** `data/tubes/<family>.xz`: one line a bundle. `data/charts.json`: the equations of the 47 families as straight-line programs. `data/fit.xz`: see above. `data/words.json`: the fixed
heads of the texts. `data/small`: 127 texts that stand once for every family (equations, joined program of the test) and two that join the sides of one statement.

**Tested.** Every one of the 53,333 texts was made once with this program and has the listed sum (64 processes, 450 seconds).

**Not here.** 323 further bundles of C7T, tubes over sharper boxes, are written by the folder `certified-cells-of-further-families`; the modules C7T.Ch..V1 and some of C7L are library.
Lean reads no file and starts no program while it compiles these texts, and `make.sh` reads nothing outside this folder (`INPUTS.tsv`: none).
