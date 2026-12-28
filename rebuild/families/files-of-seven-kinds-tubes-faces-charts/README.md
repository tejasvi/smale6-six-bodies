# Files of seven kinds: tubes, faces and charts

These are texts, not a program: 255,338 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them (one module name a line, sorted), `MAP.tsv` has one line for each kind: the pattern of its names, how many there are, the theorem above them, and one sentence what such a file says.

## Kinds of files

* 61,887 files `K1L(\..*|(_[^.]*)?)`: one side of a tube, or a part of it, is closed for every outer mass (19 m0 <= m4 stays): it lies in the union of a set without ends (RG.RestBoxKillAll) and a set without ends of the sign class k (RLF1.LeafCloseDXrG), apart from the kinds that other files treat (SideOK); other files: a sharper certificate over a smaller box, with exactly one solution at every point of it (GCertOKQ), its tests (TubeChecks), and that it lies inside the first one (boxInF).
* 61,068 files `MMNEAR[0-9]+(\..*|(_[^.]*)?)`: one finished piece of a covering (type PieceC, see WORDS.md): over a box of the parameters no point of the chart has its pair (u2, u3) in the stated region.
* 60,488 files `W[0-9]+E(\..*|(_[^.]*)?)`: files of several sorts, counted over 21 drawn by lot: a test that the kernel computes, with the answer yes: 16 chq (a tree of small boxes of the edge chart passes at every leaf), 5 chq6.
* 49,826 files `E[0-9]+CFND(\..*|(_[^.]*)?)`: one piece of the zeros of the seven equations over a cell of x2 and x3: the kernel's tests of its tiles (interChunk); and from them: closed, bounded over each x2, x3, its zeros are inner points, and every kite in the range that the proof treats that lies in it has real W2 and W3 (PieceFacts)
* 8,351 files `HPG[0-9]+F(\..*|(_[^.]*)?)`: files of several sorts, counted over 21 drawn by lot: a test that the kernel computes, with the answer yes: 13 qtChunk (some coarse cells of the box), 2 edgeChunk2 (some boxes at the edge), 2 geomOk2 (the geometry of the tree); a statement: 2 PieceFacts (the facts of an added piece); 2 of other sorts.
* 8,224 files `FAH1\.(T5C5|K5H|G5|A1V2|F5Split|L1).*`: trees of boxes with their numbers: the kernel tests each tree (ftreeTMB), and the answer is yes; some of the files put such files together, and 8 hold lemmas written by hand. The other files of this kind, `FAH1.F5C5..`, come out of the program folder `pieces-along-a-circle-in-nine-cells`.
* 5,494 files `E[0-9]+CFAM(\..*|(_[^.]*)?)`: files of several sorts, counted over 21 drawn by lot: a test that the kernel computes, with the answer yes: 8 edgeChunk (some boxes at the edge), 8 interChunk (some boxes inside), 1 geomOk; a statement: 4 PieceFacts (the facts of an added piece).

## Size

The texts together take about 2 GB packed.

## What Lean reads while it compiles such a file

The imported modules and nothing else. All texts of this folder were searched for names of files and for the words with which Lean reads a file or starts a program (`natfile%`, `include_str`, `IO.FS`, `IO.Process` and their like); none has one.

## What changed after this page was written

Other folders of this package give some of the files that this page counts, so they were taken out of `MAP.tsv` here: of 255,338 files 131,301 stay. Where this page, or a list of names beside it, gives a larger number, `MAP.tsv` counts. A line of `MAP.tsv` that begins with `list:` has its names in the list that it names. `rebuild.py` knows for every file which folder gives it.
