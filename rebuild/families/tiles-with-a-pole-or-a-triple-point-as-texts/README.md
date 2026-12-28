# tiles-with-a-pole-or-a-triple-point-as-texts

2,110 Lean texts of package C41T (the tiles of cell 41, used in input 6): 17 small squares of the parameter plane for which the programs of the folder tiles-by-following-the-roots do not suffice.

A tile is a small square in the plane of one complex parameter a2. Its closing theorem says: for positive masses and a configuration that satisfies the equations of the case (TTRMass, TTRHypNKB and the closing equation of a2 and a3) and whose parameter a2 lies in the square, the linear system J7 with dz1 = 0 has only the zero solution (J7Inj). The names are explained in the folder tiles-by-following-the-roots.

- 16 pieces `C41T_PPTV_tP15_vM31_h5_q10_q01_q<..>_q<..>`, 2,100 files: in this square one solution of the closing equation comes close to a pole of the equation, and the usual test of its disc fails there. The special leaves (package TTRG2.Pole) test the other 107 solutions as usual and settle the last one with one more check.
- One piece `C41T_PP_uM17_vM47_h6_q01_q11_q11_q10_q11_q10_q00`, 10 files: here several solutions of the closing equation lie close to one point. They are enclosed together as one cluster (package GR1Q.ClusterV3).

A piece consists of base data (Anc), numbers of the certificates (D0, D1, ...), data of the special leaves (CL...), checks that the kernel computes on whole numbers (P00, P01, ...) and the closing file (Final).

texts.list has all names. The texts lie in a pack beside this folder (TEXTS.tsv.zst there: module, SHA-256, pack). They are as they were compiled; the first comment of a file names the program that wrote it.
