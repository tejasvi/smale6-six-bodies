# What the words on these pages mean

The pages (`README.md`) and the maps (`MAP.tsv`) describe some 150 million generated Lean files in short sentences. A few words come back on many of them. Here is what they mean, each with the name of its Lean definition. Where a page and a definition differ, the definition counts. The same short name can stand for different definitions in different modules (`TubeC`, `TubeP`, `QK`, `TriHK` do); the full name counts.

## Four bodies and six

The theorem is about six bodies. Most systems of equations on these pages are smaller. They belong to a cluster of four of the six bodies that stays together at an end of a curve of configurations, and describe it to leading order. [`inputs`](../inputs) says for each input what is asked of this cluster; the paper calls it Q and its bodies 1, 2, 3 and 4.

* `NKTube.DC10.Z10` (input 33): ten equations in ten complex unknowns, the central configurations of four bodies with the masses 1, m1, m2, m3, taken over the complex numbers. The three real parameters are the masses m1, m2, m3.
* `F7_poly` (input 35): seven equations in seven complex unknowns with two real parameters x2, x3: four bodies in a kite (`HpureVirialExterior.KiteSol`), two of mass 1 opposite to each other and two on the axis between them. x2 and x3 say where these two stand; their masses M2 and M3 follow from the solution.
* A block (`RG.BK`, input 3): four of the six bodies, the numbers 1, 2, 3 and 5 in the files, by the mass ratio m2/m1 and seven complex numbers for positions and distances.

Where a page calls such a system "the equations of the six bodies", read it in this sense.

## Solution, zero, root

A point of C^n at which all equations of a chart vanish: complex numbers, at real parameters. "A solution" on these pages is a solution of the chart's equations. That it is real, or that it is a configuration of bodies, is said separately.

Two words with "real" in them. `BGL3K.RealNK.RealQ` (also `CKill1.RealQ`): the six numbers R01, ..., R23 of a solution of the ten equations are real multiples of one and the same number z with z^3 = 1; "a real solution" on such a page means this. `M1LA.RealizesN`, `M1LA.RealPair`: here "real" stands for "realized" and not for real numbers: a stored solution has the box and the rectangles that its record states.

## Tube, and "inside the stated discs, boxes or rectangles"

A tube is a box of real parameters, a centre for every unknown (a polynomial in the parameters) and radii. There are two kinds, and the numbers in the file tell them apart.

* **One radius for the real and one for the imaginary part of each unknown.** The file has the lists `rR` and `rI`, or a list `radN` with twice as many numbers as there are unknowns. The region of an unknown is a rectangle: |Re(w - c)| <= r(j) and |Im(w - c)| <= r(n + j). Definitions: `MixHoTM.KG.inX`, `HA1.GK.KDataA.inX`.
* **One radius for each unknown.** The file has records with one list `rad`. The region is a disc: |z - c| <= r. Definition: `PTMCore1.InTube`.

Some pages say "disc" for files of the first kind. Read "rectangle" there.

What a tube theorem says differs by its name. `tube` (modules `PK2.*` and those built like them), `TubeC`, `TubeB`, `TubeBd`: at every point of the box there is a solution in the tube, and it is the only one there. `GCPC.TubeP`, `LCJ.TubeT`: at every point of the box there is a solution in the stated rectangles; that it is the only one is not part of the statement. `loc`: every solution in the tube lies in a smaller one.

## "No end in this set", "closed"

`RG.RestBoxKillAll B` and `GBRest.EdgeClosed P` speak of ends of curves (type `UnscaledCell147CurveEnd`) with six masses m0, ..., m5. For every end in the set they give `GBR9.Red9At`: from a list of facts about the end follows a contradiction. The list has the positive masses, the positive energy with its lower bound (`End147E`), a determinant that is not 0, the equations of one of the cases into which the proof divides these ends (case (B), `CaseBDataAt`), and facts that the library proves for every end of this case. So no end with these facts lies in the set; the other cases have theorems of their own. Some kinds of ends are left out in the statement itself, and other theorems of the proof treat them:

* `CBG1.AnyIso`: two of the masses m1, m2, m3 are equal and the positions are symmetric to each other in the way that the definition states;
* `Rc0cR1.MonoACond`: D24 D01 = D14 D02 and D34 D01 = D14 D03 (the sign class "Mono"), D45 is not D05, and the energy of the block is real;
* only in `RG.RestBoxKillAll`: `RG.EqCubesAt`, the ratios D25/D15 and D35/D15 have the cube 1.

A page that says "no end in the whole box", "no curve of solutions ends there" or "no end .. apart from three kinds of ends that other files treat" says it in this sense: for the ends of this case, and with these exceptions.

Many of these sets hold points of one sign class only, and then the statement speaks of the ends of this class. The class "Mono" often stands only inside the definition of the set (`RgS0`, `RgM`, `WinQ`, `F2PartG`, `F2FPartRM` and others) or of the statement (`HvLeafKill`, `LeafCloseM`, `LeafCloseHM`, `LeafCloseSM`), or in a premise (`hMonoR`).

The sets that belong to the certificates of the census of input 3 (`CellDF`, `CellH`, `CellZ`, `HVRKM.CoreP.PairZM`) hold points of the first of the three mixed classes only (`C1PL.Cls.mix1`), over the zeros that the certificate follows, with m4/m0 = s^2 and 0 < s <= 1; s^3 is the third parameter of the certificate.

The sets of windows and cells (`CLSetTS`, `CLSetTSneg`, `CLSetTS12N`, `S1SetTS`, `S2SetTS`, `S3SetTSN`, `cellGPP`, `cellGPPR` and their like) hold only the points over the solution that one record encloses, with the parameters of the record in a smaller box; for those with `SetTS` in the name the square root of m4/m0 lies in a stated interval. Points over other solutions with the same parameters do not belong to them, even where a page says only "the window" or "the box".

`FCC2A0B.EKE.MonoBoxKillAll B` treats the second of the three kinds: it speaks of the ends that have `Rc0cR1.MonoACond`, and leaves out the first and the third kind.

"The heavy range" (`HVRK.HvEdge0Box (1/20) 10^4 ..`): 19 m0 <= m4 and m0 + m4 at least 10^4 (m1 + m2 + m3 + m5), without a part near its face, which has a set of its own (`RCF2.F2F.F2FHBox`). `HVRF.FL.HvLeafKill`: every point of the class "Mono" in this range whose block lies in the set belongs to a set that is closed in the sense above.

## "Closed for every outer mass", "for every end mass"

`RLF1.LeafCloseDXrG T s k` is `EdgeClosed` for the ends whose block lies in the set `s` and has the sign class `k`, with

    T (m1 + m2 + m3 + m5) <= m0 + m4    and    19 m0 <= m4,

but for the ends with `GBCore.MonoAt` (the sign class "Mono"). "For every outer mass" means that T is 0 or any real number: nothing is asked of the size of m0 + m4. The condition 19 m0 <= m4 stays. "From outer mass 10^4 on" means T = 10^4.

## "r_K between 1/20 and 1", "the closed set"

r_K (`rK`, the fifth coordinate of a gauge point) is the ratio m4/m0. A block lies in `HDFIN.KW p` if `EdgeClosed` holds for the ends with this block, the sign class `p` and m0/20 <= m4 <= m0, but for those of the kind `EqCubesAt`. `RTHD1.InKW p S`: the set `S` and its image under the change of sign lie in `KW p`. This is the other side of the range of `LeafCloseDXrG`, where m4 is at least 19 m0.

## "An end with the signs of the core"

`Q12R.NoEnd` and `Q12F.NoEndK` speak of the ends over one lift of one solution for which, with a real number s and s^2 = m4/m0,

    D14 = i s D01,    D24 D01 = - D14 D02,    D34 D01 = - D14 D03.

`NoEnd` says that there is none, `NoEndK` that such an end lies in a set that other files close. Ends with other signs are treated by other theorems.

## "Excluded", "killed", "meets an exclusion criterion"

`T1P`, `T1PL`, `TriHoldQ`, `TriHK`, `HK3`, `QHQmixed`, `QK`, `LeafQ`, `KillAt3` are properties of a solution of the equations of four bodies. A file proves one of them for every solution in a tube. What follows from it for the six bodies is proved once in the library. The property does not say that the point is no solution, and not that it is no central configuration of the four bodies. Where a page says "no solution in this cell belongs to a central configuration" (or "to a relative equilibrium") "with positive masses", read it in this sense.

## "No core", `Kill6`

A core (`GBC127A1.TH3.NkCore`, input 33) is the data of the four bodies at an end of a curve: positive masses, positions, distances and some numbers of the two other bodies, with the equations and side conditions that the proof has derived for such an end. `GBC127A1.TH3.BoxKillF R`: no core that is nondegenerate (`AugInjD`) lies in the region `R`. `BOXKIT1.KillT T`: none has its point (three masses, ten unknowns) in the set `T`, with a side condition on the numbers `dzDC`. `BOXKIT1.Kill6 T`: the same for `T` and for its five images under the symmetries of the equations (a third of a turn, the change of sign). A page that says for such a theorem "the tube is excluded" or "no end lies in it" means this. It is not a statement on curves, as `RG.RestBoxKillAll` is.

## "Solutions run off only there", `EndOK`

`P1B4H1.EndOK M T` (input 33) says: there is one number R such that, over all masses of the set M, every zero of `Z10` whose first four unknowns are comparable (none is more than 16 times as large as another) has these four at most as large as R, or lies, with its masses, in the set T of tubes. So over M such solutions can become arbitrarily large only inside T, and with an empty T not at all. Zeros whose first four unknowns are not comparable are treated in other files.

## "Off the slice", "the D form", "outside the region", "a label", input 1

`NSDFormGb.NSDFormPoint` holds the data of an end of a curve in the case of input 1: real numbers a1 > 0, mu2 >= 1, mu3 > 0, r > 0 and complex numbers u, v, l3, P, Q, x12, x13, x23 and some more, with the equations and side conditions of this case. In the **D form** the masses are divided by the first one (mu2, mu3 are quotients of masses) and the distances by a common factor. **The slice** is the part where m0 = m4 (in the D form r = 1) and the third root of unity zeta is 1; a point **off the slice** does not have both. The slice is treated by files of its own. `NSDFormTarget` says that there is no such point off the slice.

`KillOKPol`, `KillOKPl`, `KillOKUi`, `KillOKGZ`, `KillOKZQ`, `KillU0P` and others of their kind say it for one box of one chart: no such point outside of the region `Reg` has its coordinates in the box. A chart takes some real and one or two complex numbers of the point as coordinates, for instance polar ones (`KillOKPol`) or a zoom near mu2 u = -1 (`KillOKGZ`, `KillOKZQ`). The region stands in the statement; what lies in it is treated by other files.

Over one place of a box a point can still have different signs of the three square roots x12, x13, x23: these are 8 **labels**, in files that also count a cube root 24 (`SlotH1.Lab.KillLabC` speaks of a single one). "The labels that are open on a box" are those that no test has settled there yet.

## "The piece", "no solution that counts lies over the box", inputs 24 to 27

`RGK1.D3G.PieceC C` holds a set of real parameters, a region for the pair (u2, u3), and the proof that no point of the chart `C` with its parameters in this set has its pair in the region. `C` is `CHTail.LC.LeadCoreS 1` or `D3ASM1.Core.LeadCoreSU 1`: the points with positive masses that fulfil the equations and side conditions of the chart. The 120 solutions that such a file encloses serve this proof: over the pair there are no others, and each of them is excluded. Points with the same parameters and another pair belong to other pieces. A page that says "no solution that counts lies over the box" for such a file means this.

`JR4K.BIG.PC.Piece T M` (input 33) is something else: over every mass of the closed set M exactly one solution of `Z10` lies in the set T. Where a page says of a cell, a tree of cells, a slab, a joined piece or a union "exactly one solution (one zero) over every mass", it means this: exactly one in the tubes of these files. The statement says nothing of solutions outside of them.

## "A closed box", "no solution of the chart's system over the box"

These charts have two real parameters, a complex unknown P and a second one, Q, which is a cube root of a function of the others. A box has eight ends: two for each parameter, two for the real and two for the imaginary part of P (in a few files of Q), as whole numbers in units of 2^-40. `BoxClosed_<chart>` (also `BoxClosedP_..`, `BoxClosedQ_..`) says that there is a tree of halvings of this box for which the test of the chart answers yes, and nothing else. What follows from it is the theorem `boxClosed_<chart>_sound` of the chart: at no point of the box that meets the conditions of this theorem does the system of the chart (`KSys_<chart>`) hold, whichever cube root Q is. The conditions differ from chart to chart: |P| is at most a stated bound, for instance 17/16; often a bound for Q, a further relation, or the region in which the chart is used; beside an edge the coordinate of the edge is positive. Points that do not meet them are treated in other files. A page that says "a closed box holds no solution of the system of the chart" says it in this sense.

## "A valid tube", "leaves out", input 35

There the equations are seven, `F7_poly`, with two real parameters x2, x3 and seven complex unknowns, of which the first two are W2 and W3. `HpG354L.TubeMasterV1.ValidTubeIS4` says four things of a set of parameters and unknowns, over a box: it is closed; over each pair of parameters it holds finitely many solutions; for each pair in the box and each solution in the set over it, the set holds every point near that solution that stands over the box; and each solution in it has the property `KillPredRealWInScope`. This property does not say that the solution does not count. It says that one of these holds:

* (W2, W3) is (x2, x3) or (-x2, -x3);
* W2 and W3 are both real;
* one of the two masses M2, M3 that belong to the solution is not real, or is negative, or M3 (x3 - x2) > 2 x2;
* no configuration of the range that the proof treats (`KiteSol.InScope`) gives this solution.

So a configuration in that range whose solution lies in a valid tube has real W2 and W3. That is what the next step of the proof uses.

## "Under a premise", also where the page does not say so

Many theorems have premises that speak of other files: the check of a tube (`H8`, `LayOK`, `TightOK`), `EdgeClosed EqCubesReg`, `BranchRoots3P`, `StageZ`, a family of enclosures (`FAB`) and others. These are proved in other files of the proof and put in where files are joined; the main theorem has none of them left. A page that says "closed", "excluded" or "no solution" says it under the premises of its theorem.

The most frequent ones: `TightOK c d`: over the box of the record `d` the solutions of the wider certificate `c` lie in the smaller region of `d` (`TightOKR`: the same in turned coordinates). `CertOK0R c`: at every point of its box the certificate `c` holds one solution and no second one. `hbu`: some expressions of the chart are not 0 at the points of the record. `hK : 120 ≤ R.length`, in front of a `piece`: the record `R` holds all 120 solutions; a file whose record has fewer says nothing by itself, and a file that joins it with others does the count. `hLab`: the label of the end, a number for its signs and branches, lies in a stated list. `hRgM`, `hMonoR`: the points belong to the sign class "Mono". `hZ : ∀ p ∈ Rg, RCF2.zetap p ≠ 1`: zeta is not 1 at the points. Often also that the masses, or the ratio m4/m0, are real and positive. The statement in the Lean text has all of them, and a file that uses the theorem has to prove them.

## "The kernel computes the test and it answers yes"

The file proves `test numbers = true` by evaluation in Lean's kernel (`decide +kernel`). What the test means is a theorem of the library, proved once, usually with `sound` in its name.

Some tests stand on many pages. This is what a yes shows, with one definition for each; other modules have tests of the same name for other systems of equations.

| test | a yes shows | definition |
|---|---|---|
| `tubeBC`, `chunkBC`, `chunkBV` | over the whole box exactly one solution lies in the tube of a record; some stated unknowns are not 0 there; and the conditions that the record lists as reasons why the solution does not count hold in the whole tube. A chunk is a run of records | `PTMCore1.tubeBC` |
| `sepRB`, `sepRBc` | the tubes of some rows of a list lie apart from every later tube of the list | `TSW1.NPG.sepRB` |
| `kcheckT`, `ellOK`, `certOKF`, `rowRinF`, `kcheckA` | the interval Newton test (Krawczyk) of one certificate: at every point of the box exactly one solution lies in the tube. For `kcheckA` this needs a second test, `zinvOK` (the approximate inverse is one to one); alone it shows that there is at most one | `HA1.GK.TM2.KDataT.kcheckT`, `HA1.GK.KDataA.kcheckA`, `PKL.Fast.certOKF` |
| `finOK`, `rowOK`, `colOK` | the parts of such a test for one piece near infinity: a head, six rows, six columns | `C143ESC.Piece.finOK` |
| `checkLeaf` | the same kind of test on a box times the closed unit disc of one more unknown (most files) | `AkC31.E.D1U123.checkLeaf` |
| `chkHB` | over an interval of a real parameter exactly one solution lies within the stated radii of a polynomial | `RouteC.chkHB` |
| `checkPair` | two solutions that nearly meet are enclosed together: their middle, their direction and the square of half their distance are the only solution of a system of their own, and both lie in the listed hulls | `MixPair1.PairTM.checkPair` |
| `checkTileHybR3`, `checkTileG`, `diagTileOk2D` | over a small box in x2, x3 exactly one solution of the seven equations of input 35 lies in a tube around a cubic polynomial, and a sign shows that it does not count, or it is its own mirror image | `HpureTM5R3V2.checkTileHybR3`, `CTK.CheckV1.checkTileG` |
| `checkSheetTree`, `checkSheetTreeG`, `checkAllSheetTrees` | a tree over a box in m2, m3: on every leaf exactly one solution lies within radii of quadratic polynomials and has a stated reason why it does not count, and leaves that touch hold the same solution on the common edge. Leaf tests with `NK` in the name, and leaves with the reason number 9, leave the reason to other files | `C143NonReal.TM2CheckV1.checkSheetTree` |
| `treeCheck`, `treeCheckF`, `treeCheckW`, `treeCheckS`, `treeCheckT` | a tree of cases over a box of input 1; the answer is a pair. `true`: on each part the named tests settle the labels that are open there, or the part lies in a region that other files treat, or it stands in the list behind, with the labels that stay open. An empty list: nothing is left over | `NSO2.Tree.checkTree` |
| `okAt`, `okRange`, `okRangeG` | the same for the pieces of a box, one piece or a run of them. In files that use `PackW.okB` nothing is left over, in files that use `SlabK.okAtG` the parts left over are listed pieces with higher numbers | `NSO2W.PackW.okB`, `NSO2.SlabK.okAtG` |
| `chunkRangeOK6` | for a run of boxes a small tree settles all labels that are open on each of them | `NSO2.Fan.chunkRangeOK6` |
| `treeCheckN`, `checkTreeWith`, `checkPT`, `chkRT3`, `chkRT5`, `chkRT6`, `chkWTreeXGo` | a tree that cuts a box, or a rectangle for one unknown: at every end one of a few tests in whole numbers passes; the tree says which | `C133R2.treeCheckN`, `WY2.FW.chkWTreeXGo` |
| `checkCover` | the parts of a tree fill a rectangle in two parameters, and the test of every part passes | `HpureHRDefsV2.HRTree.checkCover` |
| `treeOK`, `pieceOKGt`, `slabQL`, `slabQL6`, `slabQLX5` | the covering test of input 20: a tree cuts the wide disc of one piece into squares; each lies in the inner disc of this piece, of another listed one or of a mirror image, or outside of what has to be covered | `C143ESC.CovT.treeOK`, `C3RC.pieceOKGt` |
| `GapOKQ` | two neighbouring boxes: on their common face the solution in the narrow tube of the one lies in the tube of the other | `C147LB.HBGL.GapOKQ` |
| `posTc` | the real part of a stated expression is positive for every point of the box and all values in the tube | `C147LB.posTc` |
| `leafBool2` | one leaf of a tube: the interval Newton test, four signs that fix the branch and keep unknowns off 0, and that the leaf lies in its box and rectangles | `C143L1.leafBool2` |
| `regionOK16`, `regionOK18` | a small region with the records over it is cut as listed, and every combination of these records passes a test that shows that it does not count | `SWT1.SPL.RegT.regionOK18` |
