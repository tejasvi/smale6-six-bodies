# Windows of the band chart in which a pair of bodies escapes, graded form

This folder writes 39,156 Lean files of the proof (names `RBCLEBGW.<row>.<division>. ..`, for instance `RBCLEBGW.QM00007.U4V8.WM`, and `RBCLEBGW.<strip>.<division>.S1`), byte for byte as they were compiled. They close the thin end of the band chart, where all numbers are graded by powers of one small quantity. The folder holds a few programs, the numbers they start from (4 MB) and one call.

    bash make.sh MODULE OUT

writes the Lean text of `MODULE` below `OUT`, and with it all other files of the same window, because they are searched together, and the first file of the strip that the window belongs to:

* `<strip>.S1`: the box of masses, the tube around the root and the first division of the box, for all windows of one strip (`program/stage_one/strip_stage_one.py`; ten windows have an `S1` of their own, `window_stage_one.py`);
* `SW`: the range of the slab of the window (`program/window_slab.py`);
* `E.Data`, `E.C0`, `E.C1`, .., `E.Hok2`: the cover of the window by smaller boxes with one test each, as numbers and as checks that Lean's kernel computes (`program/cover/window_cover.py`, then `program/share_steps.py`, which only shortens the spelling);
* `WM`: the theorem of the window, `kill` (`program/window_theorem.py`, `.._TM2.py`, `.._first_form.py`).

**Needs**: bash, awk, zstd, Python 3.9 or later without further packages. Nothing is fetched, no path is fixed; each call works in a folder of its own below `OUT/.work` and moves the finished texts to their places, so calls may run side by side, also for one window; `OUT/.work` can be deleted when no call runs.

**Time**: ten seconds to some ten minutes a window on one processor, for 5 to 90 files (four windows, `QM00947`, `QM01068`, `QM01073`, `QM01078`, two to three hours); the whole family (2,131 windows, 377 strip files) some 110 processor hours. Memory: 2 GB, at most 6.

**Faster with a C compiler**: the arithmetic of the cover can run in C, with the same whole numbers; a window then takes a few seconds in most cases:

    cc -O2 -shared -fPIC -o forms.so program/cover/fast_forms.c
    FAST_FORMS=$PWD/forms.so bash make.sh MODULE OUT

`fast_forms.py` puts the compiled program in the place of one function of `window_cover.py` (`run_tail`). At the start it does a short list of steps both ways and takes the Python functions
if a number differs; where a number does not fit into 1,472 bits the Python function does that list of steps.

**Where the numbers come from**: `data/windows.tsv.zst` has one line a window: name, line, cell and sub-box, centre and half widths over 2^80, the range of the slab (rounded and exact), the labels, the first division, the family of tail formulas, the form and the strip. `data/strips.tsv.zst` has the strips (the slab in their line only stands in the head of the file). `data/cells.tsv.zst` has the root tubes (each stands in the proof as a theorem of its own, modules `RBCL.TightB.CL12s..`), `data/records.tsv.zst` the records of the lines, `data/tails` the tail formulas, `data/trees` the first divisions, `data/WG_v1.json` the weights of the grading, the other files the lists of steps of the rows.

**Does it repeat to the byte?** Yes. The search has no random choice; all numbers are whole numbers over 2^80, floating point only chooses where to divide. All 39,156 files were written by this folder and compared with the published list of SHA-256 sums: every one is the same. Another version of Python or another processor could, in principle, choose another division; then the window is still closed, by other boxes, with the same names and statements.

**What the theorem of a window says** (`kill`): Every end of a curve of solutions whose gauge point lies over the box and the root tube that the file names, with a real positive ratio r_K = m4/m0 whose square root lies in the range of the slab, in the sign class Mono (GBRestQ.MonoGP3n) and with its label in the list of the file, satisfies GBR9.Red9At; three kinds of ends (AnyIso, MonoACond, EqCubesAt) are left out. The definitions stand in the library.

**What `make.sh` reads**: only this folder (`INPUTS.tsv`: none).

**What Lean reads while it compiles these files**: only the files that they import. Options that stand in no text: `--threads=1 -DElab.async=false`. One file needs 3 to 15 GB of memory.

The head comments that the programs write name the programs of that time; they are part of the texts.
