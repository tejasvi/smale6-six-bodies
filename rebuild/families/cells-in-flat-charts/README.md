# Cells in flat charts

138,677 Lean files of the packages `FWSW`, `FWSE` and `FWSU`, written by one program. They belong to 454 cells. (The other files of these packages are given as texts: in the folders `cells-in-flat-charts-rest-as-texts` and `cells-in-flat-charts-more-texts`, one in `cells-of-the-mass-ratios-single-texts` and three in `single-files-as-texts-second-part`.) A cell is a closed region of the mass ratios, cut out by planes in the logarithms of the masses, beside a surface at which solutions of the field equations run off or run together. In the usual coordinates such a region cannot be covered by finitely many boxes; in a chart in which the surface is a plane it can. For bodies i, j, k and the fourth body l the three charts are

* `FWSW`, beside the pole surface T(i;j,k): with n = m^(-1/2) the parameters are t = n_k / (n_j + n_k), g = n_i / (n_j + n_k), lam = m_l / m_j; the surface is g = 1. Masses up to a common factor: t^2 (1-t)^2, g^2 t^2, g^2 (1-t)^2, lam g^2 t^2.
* `FWSE`, beside the escape surface S(i;j,k): t = (m_j / m_k)^(1/2), g = (m_j m_k)^(3/2) / (m_i (m_j + m_k)^2), lam = m_l / m_j; the surface is g = 1. With w = 1 + t^2 the masses are t^3, t^2 g w^2, g w^2, lam t^2 g w^2.
* `FWSU`, in front of an escape surface, where the surface at which two solutions cross is the plane V = 2: t as before, p with g = 1 + 4 p^3, V = m_l t g / (m_i p (2 + 3 t^2)).

## What the files of a cell say

The cell is covered by a tree of boxes of the three parameters. For a given finite list of solutions there is, over every box, one tube for each of them: a polynomial of degree 8 in the parameters with explicit radii.

* `Ho..`, `Hp..`, `Ht..`, `H..`: certificates. Over its box the field equations have exactly one solution in the tube (two for `Hp`, three for `Ht`, for solutions that come close to each other), by a contraction test in whole numbers that the kernel evaluates, and a second test at every solution, that a property used by the files above holds there.
* `Hk..`: the same for small boxes around points at which two neighbouring tubes are compared.
* `J..`, `Jg..`, `Jl..`: neighbouring boxes hold the same solutions over their common face.
* `Gc..`, `Gp..`, `Gl..`, `UZ.T..`, `UZ.D..`: the tree of boxes and its leaves; `UZ.E..`, `UZ.Y..`, `UZ.U..`: every two leaves that touch are joined.
* `UZ.V..`: the tree covers the whole closed cell. Its theorem `cell` is what the other files use: a finite list of tubes over exactly the closed cell, with the second test at every solution in them.

## How they are made

    bash make.sh FWSU.UZ.Vrs102p2p37q32t19q16 OUT

writes that file below OUT, and with it all files of its cell (a cell is always written whole). `data/modules.tsv.xz` says to which cell a module belongs, `data/cells.tsv` how the cell is made. `data/cells/` holds for every cell the tree of boxes and, for every box, its place and one approximate solution at its centre in double precision; nothing of that is trusted. From there

1. `program/certificates.py` computes the certificates again (cells of the kind `list`; for the kind `one` the next step does it itself): Newton's method at 11 x 11 x 11 points of the box, a fit of degree 8 for the solution and of degree 3 for the inverse of the derivative, and radii for which the test holds. Where radii were widened later so that neighbours meet, they stand in the data.
2. the step script of the cell's edition (`program/parts/step.*.sh`; the programs were improved while the cells were made, `program/editions.tsv` says which files belong together) finds the points at which neighbours are compared, writes the certificates as Lean texts in the cheapest form that passes, splits long files and writes the cover test.

## What repeats, and on which machine

The files come out byte for byte. All of them were written again with this program, every cell as a whole, and compared: every file has the bytes of the file in the proof. The last digits of a search in double precision depend on the machine, and the test only needs some digits that pass, so for the same bytes one needs the same kind of arithmetic:

* Python 3.12 or later with numpy 2.5.3 (its own matrix library), on an x86-64 processor. Used here: Python 3.14.4 on an AMD processor with AVX-512, for all kinds.
* The column 4 of `data/cells.tsv` names the kind of processor on which the texts of a cell were first written: a = AMD with AVX-512, b = Intel with AVX-512, d = without AVX-512; the field `k` of a box in the cell file names the same for its certificate (`-` stands for a there). The program sets the matrix library to that kind. For the kinds a and b take an AMD processor with AVX-512, as here: on an Intel processor with AVX-512 some of the cells in `cells-of-the-mass-ratios`, which are made by the same programs, came out with other last digits. Without AVX-512 `make.sh` says so, leaves the choice to the library, and the text comes out with other last digits.
* The length and the square root of a complex number have other last digits in older C libraries than in the GNU C Library 2.43, which was used here; `program/kernel/same_digits.c` is laid in front of the system's library and gives the digits of 2.43 everywhere.
* `program/kernel/cellf_v1.c`, the fits in C, was compiled by gcc 15.2.0 with the options in its head. Another compiler may order the additions in another way, therefore its output `cellf_v1.s` stands beside it and is what is used; the machine code is then the same everywhere. `pk2k_v3.c` works in whole numbers only.

On a processor without AVX-512 many certificates of the kinds a and b come out with other last digits. Lean accepted all 72 such files that were tried, among them one whole cell; write a cell whole on one machine.

One thing can differ from run to run: the small boxes (`Hk..`), and with them the joins that go through them. Several processes look for them at the same time, and each first tries the boxes that it has found before; so the choice can depend on which process gets which task. In two cells that were written several times such a file came out otherwise now and then; the three files concerned, `FWSW.Hkfk051ihcz2oC1smxB0021`, `FWSW.Hkfk112ig7hh2x091sfRB0015` and `FWSW.Jgfk112ig7hh2x091sfRB0036`, are given as texts in `single-files-as-texts-second-part`. If the sum of another such file differs, write the cell again.

Time: a small cell (`FWSW.qfk024islZ1050sm`, `FWSU.rs102p2p37q32t19q16`) takes some seconds, a large one an hour on 16 processors and some tens of GB of memory and of disk.

Lean 4.35.0. A file reads nothing and starts nothing while it compiles; its imports are the charts and the kit of the tests in the library, and files of its own cell.

3 of the files of this family come as texts, in the folder `single-files-as-texts-second-part`: this program writes them with other digits, or not at all.
