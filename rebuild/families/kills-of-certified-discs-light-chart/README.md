# Kills of certified discs in the light chart

A program and a table that write 1,203,243 Lean files of the package `E1FLK`, byte for byte. They stand below the closing file of input 3 (`CoreTopFinalV41`). The texts together have 427 GB; the table has 0.06 GB.

    bash make.sh E1FLK.Qm26_3_31_92_p1_cv0 OUT       writes OUT/E1FLK/Qm26_3_31_92_p1_cv0.lean

**The program reads texts of the package `GCPL`.** A file `E1FLK.<root>_<ending>` belongs to the text `GCPL.<root>`, which has to lie at `OUT/GCPL/<root>.lean`; the folder `certified-discs-light-chart` writes it. 8,642 files hold certificates of another text or of several; `names/other_certificate_texts.tsv.zst` names them. If a text is not there and the folder `certified-discs-light-chart` lies beside this one, the program has it written there; else it says which one is missing. For the three samples these texts lie in `samples/GCPL`, so the samples need nothing from outside.

## What a file says

A file of `GCPL` shows that seven equations of the full problem have a zero inside stated rectangles, for every parameter in a box. A file of `E1FLK` takes one or more of these certificates (`c0`, `c1`, ..) and closes their zeros on one cell, in the sense that is stated below. It holds

* `cb`, the cell: ranges of `rho2`, `rho3`, `s` and of the real and imaginary part of `a2`, in units of 2^-64;
* `c0_pd` and `c0_d`: box, polynomials and kind of the certificate, as digits;
* one or two trees (`c0_t`, or `c0_tp` and `c0_tm`): the box is halved again and again, and every leaf names the test that closes this piece, with the numbers that the test needs;
* the statement that the test of the library says yes for the whole tree, for instance `c0_p : treeLQ c0_d .A c0_pd cb false c0_tp` and `c0_m`, the same with `true`: these are the two signs that the chart leaves open.

All tests are integer arithmetic and are checked by the kernel (`kchk`, `fchk`; `kjoin` puts pieces together). Theorems of the library, for instance `E1FLC.killedLQ`, turn the two statements into `GAPJ.End.KilledW`, for every place of the cell and every zero inside the rectangles of the certificate: each point over the zero, for both signs, lies in a set `K` with `RG.RestBoxKillAll K`. That means: no curve of solutions with six positive masses ends there, apart from three kinds of ends that other files treat (`CBG1.AnyIso`, `Rc0cR1.MonoACond`, `RG.EqCubesAt`). It does not mean that the zero is not there. Files whose head names `emit_lp` do the same for certificates of two solutions that come close to each other.

## What the program does

The trees were found by a search in floating point. The program repeats this search; it does not invent a proof of its own.

1. The line of the table gives the SHA-256 of the text, its head, its imports, the cell with its ten numbers and the certificates.
2. The certificates are taken out of the text `GCPL.<root>`. If that text has the converted form, its start values are computed again.
3. The head names the writer: `emit_lb` (versions 2 to 11), `emit_lc` (7 to 36) or `emit_lp` (1 to 15). `settings.json` holds the settings that were in use for each version, `rounds.json` those of 159 later rounds, whose files end in `_lq<number>n..`. The program tries them in this order until the text has the right SHA-256; as a rule the first one gives it. If none does, it tries rare cases. Some files hold a certificate for one of the two signs only: the other one stands in another file or is not needed. Some searches had a limit of seconds for a certificate: where it was reached, the file holds the certificate as it stood at that moment, and the program goes through the states of the search one by one. Other files were made from an older edition of `GCPL` with radii found in another way. One text, `E1FLK.Q1_15_31_42_p1_dv0`, is given again by no search: it has 81 boxes where the program finds 80, because one of them was halved once more; it lies in `data/saved_texts.tar.zst`.
4. After the search some texts were changed: another name for the faster check, long lists as definitions of their own, leaves packed into one number each, wider bounds in the test by the mass ratios. The program does the same.

A text with another SHA-256 is not written. Then the program says `no setting gives the text with the listed sum`.

## The last digits

A search in floating point depends on the last digits of matrix products and of a few functions, and these differ between processors. The files were made on AMD processors with AVX-512 (Zen 4 and Zen 5), Python 3.14 and numpy 2.5.3 with the OpenBLAS that comes with it. A smaller part was made without AVX-512; for these the program sets `OPENBLAS_CORETYPE=Haswell` and switches the AVX-512 functions of numpy off. It does so by itself. An Intel processor with AVX-512 (Sapphire Rapids) gave the same bytes for all of the 67 files that were tried there; on a processor without AVX-512 the files whose heads name `emit_lc` or `emit_lp` come out (19 of 19 drawn by lot, some 424,000 in all), most of those with `emit_lb` do not (2 of 17); the program then says so and ends with code 3. The size of the second processor cache, by which OpenBLAS cuts its products, makes no difference: 263 files with another size gave the same bytes.

The length and the square root of a complex number and the cube root end in another digit now and then where the C library is built for processors with a fused multiply-add (Ubuntu 26.04 in its x86-64-v3 form) than on ordinary systems, and Python adds complex numbers in another way since 3.14. The files were made with such a library and Python 3.14. Where a system would answer otherwise, `program/same_digits.py` puts the same calculations in place, written from published formulas. `program/cube_root_glibc.py` follows the GNU C Library and stands under its licence (LGPL 2.1 or later). A test under plain Debian 13 with its own Python 3.13.5 and C library 2.41: 447 files drawn by lot over all writers and both forms of the arithmetic, all with their SHA-256.

## Needs and time

A processor with AVX-512, Python 3.13 or 3.14, numpy 2.5.3, the program `zstd`. Half of the drawn files took less than 15 seconds on one busy core, nine of ten less than 80 seconds, some up to half an hour. The text `GCPL.<root>` has to be there before. `SECONDS_A_RUN` (default 7200) limits a single search.

OPTIONAL, ONLY SPEED: `bash program/fast/build.sh` compiles the products of polynomials (`fast_models.c`) and the exact polynomials of the centres (`fast_series.cpp`); it needs gcc, g++ and the header files of Python. The search is then three to four times faster and gives the same bits: 16,400 products were compared with numpy under two forms of the arithmetic. Without it nothing changes but the time.

## What was compared

These programs were run for all 1,203,243 files, and the SHA-256 of every text as it came out was held against the published list. 1,201,711 came out at one of the first settings and 1,531 at a later one or by the rare cases that stand above under point 3, all with the same SHA-256; one does not come out, the kept text named there. This took about 1,780 processor hours with the compiled parts, some forty files after one loading of numpy, 5 seconds a file on the average, on busy machines.

Before it 2,381 files had been drawn by lot over the 43 kinds and 159 rounds; the causes of the 15 that did not come out at once are built in. A second reader drew 220 other files: all came out the same. After the run 3,120 files, among them all of these 1,531, were made once more with the programs exactly as they lie here: all the same.

## Files of the package that are not written here

153,961 further files of `E1FLK` go out as texts: `links-of-kills-to-certificates`, `pieces-of-large-search-trees`, `large-search-trees-second-part`, `kills-of-certified-discs-as-texts` and `kills-of-certified-discs-small-groups`.

## What Lean reads

Only the imports: library modules of the packages `E1FLC`, `CBLP`, `ZLK`, `CSL1` and `CSPK`. No data file is read and no program is started while such a file compiles. Lean 4.35.0, Mathlib at commit 56a005855ea1.
