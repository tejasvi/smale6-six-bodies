# Remaining short families: as texts, part 1

115,277 Lean files in 51 families, all names in `texts.list`; `names/` has the same names by family, one list for each line of `MAP.tsv`. In the first
column of the table a `#` stands for any number. Most of these files were printed by programs out of tables of numbers that a search had found;
as texts they are small, so they go out as they are. Files of the same families that another folder of this package writes or holds are not
listed here.

The texts lie in the packs of the folder `short-files-of-many-kinds`; the table `TEXTS.tsv.zst` beside those packs names the pack of every
text. One of them, `U0WS.CensAsm`, lies in a pack of this folder.

| family | files | compiled file, packed (KB) | what a file says |
|---|---|---|---|
| `EP1G3` | 16 | 47 | a glued piece: a set of masses and a family of solutions of the ten equations over it, each of which meets an exclusion criterion (PieceP with KillG) |
| `EP1G14` | 28 | 47 | a glued piece put together from smaller ones: a set of masses and a family of solutions of the ten equations over it, each of which meets an exclusion criterion (PieceP with KillG), and the inclusions that the join needs |
| `WPC14` | 1,758 | 101 | trees of boxes: the kernel computes the test chkTreeD3Kw1All on each box and it answers yes; other files conclude from such tests that blocks lie in a closed set (KW1) |
| `WPC56` | 3,781 | 101 | trees of boxes: the kernel computes the test chkTreeD3Kw1Tight on each box and it answers yes; other files conclude from such tests that blocks lie in a closed set (KW1) |
| `RCKitA#` | 3,944 | 101 | boxes of one chart in input 3: no point with the facts of the chart (A2FactsGen) and the stated bounds on its numbers exists; and what the tests give on such boxes (QA, QB, QK) |
| `WPC79` | 6,843 | 101 | trees of boxes with the test chkTreeD3Kw1All, and what follows: every block of a listed set and its image under the change of sign lie in KW1 of the class (no end with this block, D45 = D05 and m0/20 <= m4 <= m0, apart from the kinds that the definition leaves out) |
| `C#ONRCH#H#` | 1,395 | 101 | input 20 where zeros run off: the kernel tests parts of a cover (covPXLR3), and from them: every zero near a limit point of the stated kind lies in the listed tubes (Cover1E_P1_if) |
| `SPSENZ` | 977 | 102 | some escape cells: each a box of x2 and x3 with the pieces that hold its large solutions, and a bound for all solutions outside of these pieces (EscCell) |
| `C#C#CK#~F#EpV#P#S#fG#` | 982 | 102 | over a box of three real parameters, put together from smaller boxes, the condition Q of one chart holds at every point (theorem cover) |
| `ppmGa` | 1,939 | 103 | files of several sorts, counted over 21 drawn by lot (a file may count twice): a test that the kernel computes, with the answer yes: 19 posG (a stated expression is positive over the tube), 4 kcheckA (a Krawczyk certificate with all its rows), 3 nzA (stated unknowns are not 0 over the tube), 3 zinvOK (a matrix is shown to be injective) |
| `SLPR` | 4,810 | 103 | files of several sorts, counted over 21 drawn by lot (a file may count twice): a test that the kernel computes, with the answer yes: 10 auxOK (the added test of one tube); a statement: 2 SlotE, 2 mem, 1 LeafCloseDXrG (no end has its block in the set, in the sign class k and with 19 m0 <= m4, apart from the kinds that other files treat); a stated value: 1 cvT; data for the files above: 12 TubeD (the numbers of one tube), 2 ExEvW (a record of existence), 2 SlotEv; 1 of other sorts |
| `R#SE` | 1,894 | 104 | no end of a curve of solutions has its block in the stated set, in the sign class k, with 19 m0 <= m4 and from the outer mass 10000 on, apart from the kinds that other files treat (RLF1.LeafCloseDXrG) |
| `E#WF` | 1,933 | 104 | one cell: over every mass of it a solution of the ten equations lies in its region, and only one (held); each solution in the region meets the criterion TriHoldQ, or a wider form of it (TriHKx) |
| `DSgnPoleTreeTEW#V#` | 955 | 105 | every gauge point with the side conditions of the core whose block comes from a certificate near a pole, in one of its two lifts, lies in a set B with RG.RestBoxKillAll B (KillR) |
| `C9332ASM1` | 2,720 | 105 | one cell of the two parameters of the seven equations: its pieces with their facts and one bound for all other zeros (EscCell), the passage to a neighbouring cell at a common point (EEdgeEE), and what a chain of such cells gives: the pieces hold every zero over the cell, and the kites over it have real W2 and W3 (EComplete, CellReal) |
| `ppmGbC` | 3,773 | 106 | solutions over one box, each with its certificate: the kernel computes the interval Newton test (kcheckA), that some numbers stay off 0 (nzA), and that one expression is positive, which excludes the solution (posG) |
| `RKLFHProd` | 924 | 108 | files of several sorts, counted over 21 drawn by lot (a file may count twice): a test that the kernel computes, with the answer yes: 5 tcellD, 5 tcellOK6z2; a statement: 11 RestBoxKillAll (no end has its point in the set, apart from the kinds that the definition leaves out), 5 GoalAllB |
| `CaseIpB#SheetSPkM` | 1,854 | 108 | files of several sorts, counted over 21 drawn by lot (a file may count twice): a test that the kernel computes, with the answer yes: 14 checkMainL4bMain (one box of a sheet), 7 checkMainLPAnn (likewise), 6 checkMainL4a (likewise), 2 checkMainLPiMain, 2 checkMainLPiP1 |
| `VRES#` | 4,644 | 108 | files of several sorts, counted over 21 drawn by lot: a test that the kernel computes, with the answer yes: 8 vsubChkISl, 6 crossOK2 (the tubes of two records fit to each other), 1 subB; a statement: 2 TightOK (every solution in the box of the record keeps the bounds of its tight box), 2 VKill (every end of the sign class Mono in the heavy range whose block lies in the set lies in a closed set), 1 RestBoxKillAll (no end has its point in the set, apart from the kinds that the definition leaves out, for points of the sign class Mono in 1 of them); 1 of other sorts |
| `TTRG2` | 85 | 108 | the classes of solutions over one box near the end of a chart: the kernel tests the certificate of each class and that no two of them meet (checkClassP, sepPairD, lowCheck), and all answers are yes |
| `PMSE#V#` | 918 | 109 | no end of a curve of solutions has its point in the stated set, apart from three kinds of ends that other files treat (RG.RestBoxKillAll) |
| `K4A10267` | 1,433 | 109 | certified tiles of the seven equations: the kernel's test of each tile, as it stands and for its use on the images of the solutions under a symmetry (tileOkF), answers yes |
| `FKQ#C` | 1,833 | 109 | one corner of a side of a tube, in a blown-up chart: the blocks of the solutions whose point lies in the box are closed for every outer mass (19 m0 <= m4 stays), by tests in the kernel (ZK, Z: forms of RLF1.LeafCloseDXrG) |
| `CENC` | 5,415 | 109 | files of several sorts, counted over 21 drawn by lot: a statement: 5 StOK (the tests of one state), 4 StOKc (likewise), 1 CellOK (the count of the lifts over one cell); data for the files above: 10 StRec (the records of one state); 1 of other sorts |
| `PHUC#` | 894 | 112 | no end of a curve of solutions has its point in the stated set, apart from three kinds of ends that other files treat (RG.RestBoxKillAll) |
| `C#C#CK#~F#EmV#P#S#pG#` | 885 | 113 | over a box of three real parameters, put together from smaller boxes, the condition Q of one chart holds at every point (theorem cover) |
| `C#C#CK#~F#EpV#P#S#pG#` | 877 | 114 | over a box of three real parameters, put together from smaller boxes, the condition Q of one chart holds at every point (theorem cover) |
| `C#DGW#C` | 870 | 115 | trees of blocks of a cover of masses: every block is good for the cells that it names (OK); and the table of these cells |
| `ppmY` | 2,605 | 115 | files of several sorts, counted over 21 drawn by lot (a file may count twice): a test that the kernel computes, with the answer yes: 20 posG (a stated expression is positive over the tube), 8 nzA (stated unknowns are not 0 over the tube), 5 kcheckA (a Krawczyk certificate with all its rows), 3 zinvOK (a matrix is shown to be injective) |
| `CellO#T#C#Orb#Prop#RcIntV#B#C#` | 852 | 117 | for a box of the parameters there is a tree of cuts on which the kernel's test rcCheckTreeV2 answers yes |
| `W#XF` | 14,504 | 117 | steps of the exclusion of one record: the results of a fixed calculation on a cell lie in the stored enclosures (stage1PassH5r), no block of the heavy range comes from the record (DeadOK5), or the closed set itself (RG.RestBoxKillAll) |
| `ZariskiLockP#C#` | 847 | 118 | beside the 39 inputs: no solution of one class of equations (P103AlgData) has its number r in the stated short interval; with the interval arithmetic for it |
| `HoTMP#` | 1 | 120 | a certificate of one solution over a box: its numbers (SingleCert), the result of the interval Newton test (KrawConcl), and that the stored solution has the box and the rectangles that its record states (RealizesN) |
| `DSgnPWC#` | 822 | 122 | no end of a curve of solutions has its point in the stated set, apart from three kinds of ends that other files treat (RG.RestBoxKillAll) |
| `U#WS` | 3,254 | 122 | files of several sorts, counted over 21 drawn by lot (a file may count twice): a test that the kernel computes, with the answer yes: 6 certOKGU (one certificate), 1 certOKCl, 1 isG; a statement: 5 BoxNU, 5 C4Cell, 1 AllPairs; 3 of other sorts |
| `MSTRIP#P` | 3,912 | 122 | files of several sorts, counted over 21 drawn by lot: a test that the kernel computes, with the answer yes: 12 chunkBC (the test of some tubes of one box, tubeBC), 9 sepRB (a tube is apart from every later one) |
| `RkHR#` | 806 | 124 | files of several sorts, counted over 21 drawn by lot: a test that the kernel computes, with the answer yes: 14 regionOK4 (one region of a tile), 4 regionOK6, 2 regionOK16, 1 regionOK7 (likewise) |
| `P2G02T8419` | 1,008 | 124 | tiles of tubes in a chart of the seven equations: the kernel tests each tile (checkTileG) and that certain expressions do not vanish on it (checkNZTile); together a valid tube (ValidTubeIS4, see WORDS.md) |
| `C#ZH` | 795 | 126 | one part of a chart: no block in it belongs to an end with positive masses, by a test for every choice of labels (GoodZ); and from it: no end of a curve of solutions has its block in the stated set, in the sign class k and with 19 m0 <= m4, for every outer mass, apart from the kinds that other files treat (RLF1.LeafCloseDXrG) |
| `PPBN#` | 3,173 | 126 | for the parameters in one part of a box: a solution whose scaled first unknown lies in a stated disc lies, with this unknown, in the tube of the record (hk_..) |
| `SLG` | 3,946 | 127 | one slot of a census: each of its points has chart coordinates within the stated hulls (ChartIn), its record states its box and rectangles rightly (RealizesN), and each of its points with Q lies in a set B with RG.RestBoxKillAll B (LPQ) |
| `P#H#BWVP#GK#` | 780 | 128 | no end of a curve of solutions has its point in the stated set, apart from three kinds of ends that other files treat (RG.RestBoxKillAll) |
| `ppmX` | 1,545 | 129 | files of several sorts, counted over 21 drawn by lot (a file may count twice): a test that the kernel computes, with the answer yes: 16 posG (a stated expression is positive over the tube), 9 zinvOK (a matrix is shown to be injective), 6 nzA (stated unknowns are not 0 over the tube), 5 kcheckA (a Krawczyk certificate with all its rows) |
| `VQFT` | 767 | 130 | no end of a curve of solutions has its block in the stated set, in the sign class k and with 19 m0 <= m4, for every outer mass, apart from the kinds that other files treat (RLF1.LeafCloseDXrG) |
| `RGB1` | 1,472 | 130 | no block of the sign class Mono with 0 < eps <= 1/200 lies in the region of one record (KDKill; KDKillB: under one more condition) |
| `EBF#C` | 22 | 130 | files of several sorts, counted over 21 drawn by lot: a test that the kernel computes, with the answer yes: 6 ok, 4 SubC, 4 wfB (the program is well formed), 3 Cont; data for the files above: 1 Chain; 3 of other sorts |
| `WXC` | 827 | 130 | files of several sorts, counted over 21 drawn by lot (a file may count twice): a test that the kernel computes, with the answer yes: 17 kpB, 15 incB, 6 coB, 2 polK |
| `TY#BP` | 9,961 | 130 | over one box of the parameters the condition Q of one item holds at every point (theorem root) |
| `NSTG#HS` | 1,530 | 131 | every end of the sign class Mono in the heavy range whose block lies in the set lies in a closed set (HvLeafKill) |
| `FMXG` | 3,058 | 131 | every solution with its parameters in one small box and its unknown in the stated rectangle passes the test of a stored certificate (GoodS) |
| `E#H#L#` | 410 | 132 | a tube with exactly one zero over each mass, and the kill T1P at it (TubeKilledG) |

## Size

The texts of these families were not measured. Their compiled files pack to about 13.2 GB together; in two other families that were measured the
packed texts take four tenths of the packed compiled files.

## Compiling

Lean 4.35.0. The options were not collected: the usual one stands in `MAP.tsv` with a question mark. Which closing file needs a family, and by
way of which others, stands in the fourth column of `MAP.tsv`.

## Stored heads

Where a text begins with a comment `/-! .. -/`, the compiled file holds the same comment.
