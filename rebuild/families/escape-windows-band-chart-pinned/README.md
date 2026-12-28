# Windows of the band chart in which a pair of bodies escapes, near the two lines 145 and 146

This folder writes 84,390 Lean files of the proof (names `RBCLEBP.W.<row>.<division>. ..`, for instance `RBCLEBP.W.PB00050.U4V8.WMB`, and `RBCLEBP.K7.<line>.<zone>.<slab>. ..`), byte for byte as they were compiled. The windows are those of the band chart that need tail formulas with a part left out. The folder holds a few programs, the numbers they start from (6 MB) and one call.

    bash make.sh MODULE OUT

writes the Lean text of `MODULE` below `OUT`, and with it all other files of the same window, because they are searched together:

* `S1`: the box of masses, the tube around the root, the range of the slab, and the first division of the box (`program/stage_one/window_stage_one.py`, for the names with `W..` in the division `window_stage_one_graded.py`). The windows `KS`, `RS`, `RN` and `K7` have no `S1`: they stand over first files of another family (`RBCLLO.R1.L00145..`, `RBCLLO.R1.L00146..`), whose numbers lie in `data/first`; `program/slab_of_first_file.py` puts the range of the slab in;
* `EB.Data`, `EB.C0`, `EB.C1`, .., `EB.Hok2`: the cover of the window by smaller boxes with one test each, as numbers and as checks that Lean's kernel computes (`program/cover/window_cover.py`, `window_cover_K7.py`, then `program/share_steps.py`, which only shortens the spelling); in 52 windows the file `Hok2` is cut into parts `Hok2P0`, `Hok2P1`, .. (`program/cut_last_check.py`);
* `WMB`: the theorem of the window, `kill` (`program/window_theorem.py`, `.._K7.py`, `.._K7RN.py`).

**Needs**: bash, awk, zstd, Python 3.9 or later without further packages. Nothing is fetched, no path is fixed; each call works in a folder of its own below `OUT/.work` and moves the finished texts to their places, so calls may run side by side, also for one window; `OUT/.work` can be deleted when no call runs.

**Time**: four seconds to some 45 minutes for most windows on one processor, for 9 to 1,500 files; some twenty windows of the kinds `K7`, `KS` and `RF` take hours, the longest about nine (up to 3,379 files); the whole family (941 windows) some 200 processor hours, an estimate. Memory: 2 GB, at most 6.

**Faster with a C compiler**: the arithmetic of the cover can run in C, with the same whole numbers; a window then takes a few seconds in most cases:

    cc -O2 -shared -fPIC -o forms.so program/cover/fast_forms.c
    FAST_FORMS=$PWD/forms.so bash make.sh MODULE OUT

`fast_forms.py` puts the compiled program in the place of one function of `window_cover.py` (`run_tail`). At the start it does a short list of steps both ways and takes the Python functions
if a number differs; where a number does not fit into 1,472 bits the Python function does that list of steps.

**Where the numbers come from**: `data/windows.tsv.zst` and `data/windows_K7.tsv.zst` have one line a window: name, line, cell and sub-box, centre and half widths over 2^80, the range of the slab (rounded and exact), the labels, the side, the first division, its grading, the number of parts into which the last check is cut (0: not cut); for the second table the first file, the depth of the search and the form of the last file. `data/cells.tsv.zst` has the root tubes (each stands in the proof as a theorem of its own, modules `RBCL.TightB.CL12s..`), `data/records.tsv.zst` the records of the lines, `data/tails` the tail formulas, `data/trees` the first divisions, the other files the lists of steps of the rows.

**Does it repeat to the byte?** Yes. The search has no random choice; all numbers are whole numbers over 2^80, floating point only chooses where to divide. All 84,390 files were written by this folder and compared with the published list of SHA-256 sums: every one is the same. Another version of Python or another processor could, in principle, choose another division; then the window is still closed, by other boxes, with the same names and statements.

**What the theorem of a window says** (`kill`): Every end of a curve of solutions whose gauge point lies over the box and the root tube that the file names, with a real positive ratio r_K = m4/m0 whose square root lies in the range of the slab, in the sign class Mono (GBRestQ.MonoGP3n) and with its label in the list of the file, satisfies GBR9.Red9At; three kinds of ends (AnyIso, MonoACond, EqCubesAt) are left out. The definitions stand in the library.

**What `make.sh` reads**: only this folder (`INPUTS.tsv`: none).

**What Lean reads while it compiles these files**: only the files that they import. Options that stand in no text: `--threads=1 -DElab.async=false`. One file needs 3 to 25 GB of memory.

**Not made by this folder** (`MAP.tsv`): 3 files of the family belong to the library.

The head comments that the programs write name the programs of that time; they are part of the texts.
