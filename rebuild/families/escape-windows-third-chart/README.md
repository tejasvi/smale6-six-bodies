# Windows of the third chart in which a pair of bodies escapes

This folder writes 271,914 Lean files of the proof (names `S3N5F.W.S3.L<line>N.B<i><j>.<window>. ..`), byte for byte as they were compiled but for one line in the last file of each window (see below). It holds two programs, the numbers they start from (5 MB) and one call.

    bash make.sh MODULE OUT

writes the Lean text of `MODULE` below `OUT`, and with it all other files of the same window, because they are searched together:

* `S1`: the box of masses, the tube around the root, the range of the slab, and the first division of the box (`program/window_stage_one.py`);
* `E.Data`, `E.C0`, `E.C1`, .., `E.Hok2`: the cover of the window by smaller boxes with one test each, as numbers and as checks that Lean's kernel computes (`program/window_cover.py`, then `program/share_steps.py`, which only shortens the spelling);
* `WM`: the theorem of the window, `kill`, out of a form (`program/WM_T8t_v1.lean`, `WM_TZI_v1.lean`).

**Needs**: bash, awk, zstd, Python 3.9 or later without further packages. Nothing is fetched, no path is fixed; each call works in a folder of its own below `OUT/.work` and moves the finished texts to their places, so calls may run side by side, also for one window; `OUT/.work` can be deleted when no call runs.

**Time**: 5 to 10 seconds for most windows on one processor, up to some ten minutes for the few with many boxes; the whole family (54,150 windows) some 400 processor hours. Memory: 2 GB, at most 6.

**Where the numbers come from**: `data/windows.tsv.zst` has one line a window: name, place in the lists, side, sub-box, centre and half widths over 2^80, the range of the slab, the kind of the first division, the labels, the exact range of the slab, the family of tail formulas, the form of the stored numbers (plain or packed), the size of the root cell and the number of tests a file. `data/cells.tsv.zst` has the root tubes (each stands in the proof as a theorem of its own, modules `K03HGK3.TightBK4.S3..`, `TightBK8`, `TightBK16`, `TightBK32`), `data/records.tsv.zst` the records of the lines, `data/ebq8t`, `data/ebq8u` the tail formulas, `data/trees` the first divisions, the other files the lists of steps of the rows.

**Does it repeat to the byte?** Yes. The search has no random choice; all numbers are whole numbers over 2^80, floating point only chooses where to divide. All 271,914 files were written by this folder and compared with the published list of SHA-256 sums: every one is the same (the `WM` files with the old line). Another version of Python or another processor could, in principle, choose another division; then the window is still closed, by other boxes, with the same names and statements.

**One line is not as it was compiled (neutral head)**: in the head of the `WM` files (line 10) a folder name in front of a program's name was taken out; the number of lines is the same. So the text of these files has another SHA-256 than the published list, and the compiled file differs in this stored comment only: every constant, statement and proof is the same. `SUMS_OF_WM_FILES.tsv.zst` has the SHA-256 of all 54,150 texts as this folder writes them; with the old line put back every one of them has the SHA-256 of the published list.

**What the theorem of a window says** (`kill`): Every end of a curve of solutions whose gauge point lies over the box and the root tube that the file names, with a real positive ratio r_K = m4/m0 whose square root lies in the range of the slab, in the sign class Mono (GBRestQ.MonoGP3n) and with its label in the list of the file, satisfies GBR9.Red9At; three kinds of ends (AnyIso, MonoACond, EqCubesAt) are left out. The definitions stand in the library.

**What `make.sh` reads**: only this folder (`INPUTS.tsv`: none).

**What Lean reads while it compiles these files**: only the files that they import. Options that stand in no text: `--threads=1 -DElab.async=false`. One file needs 3 to 28 GB of memory.

**Not made by this folder** (`MAP.tsv`): 6 files of the family belong to the library.

The head comments that the programs write name the programs of that time; they are part of the texts.
