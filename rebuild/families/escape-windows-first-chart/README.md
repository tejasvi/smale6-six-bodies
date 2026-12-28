# Windows of the first chart in which a pair of bodies escapes

This folder writes 383,587 Lean files of the proof (names `EBGTLC1.W.L<line><N or R>.B<i><j>.<window>. ..`), byte for byte as they were compiled but for one line in the last file of each window (see below). It holds two programs, the numbers they start from (12 MB) and one call.

    bash make.sh MODULE OUT

writes the Lean text of `MODULE` below `OUT`, and with it all other files of the same window, because they are searched together:

* `S1`: the box of masses, the tube around the root, the range of the slab, and the first division of the box (`program/window_stage_one.py`);
* `E.Data`, `E.C0`, `E.C1`, .., `E.Hok2`: the cover of the window by smaller boxes with one test each, as numbers and as checks that Lean's kernel computes (`program/window_cover.py`, then `program/share_steps.py`, which only shortens the spelling; the four windows in `data/windows_without_step_three.txt` keep the first spelling);
* `WM`: the theorem of the window, `kill`, out of a form (`program/WM_v1.lean`, `WM_TZI_v1.lean`).

**Needs**: bash, awk, zstd, Python 3.9 or later without further packages. Nothing is fetched, no path is fixed; each call works in a folder of its own below `OUT/.work` and moves the finished texts to their places, so calls may run side by side, also for one window; `OUT/.work` can be deleted when no call runs.

**Time**: 15 seconds to some 10 minutes a window on one processor, for 5 to 100 files; the whole family some 1,500 processor hours. Memory: 2 GB, at most 6.

**Faster with a C compiler**: the arithmetic of the cover can run in C, with the same whole numbers; a window then takes a few seconds in most cases:

    cc -O2 -shared -fPIC -o forms.so program/fast_forms.c
    FAST_FORMS=$PWD/forms.so bash make.sh MODULE OUT

`fast_forms.py` puts the compiled program in the place of one function of `window_cover.py` (`run_tail`). At the start it does a short list of steps both ways and takes the Python functions
if a number differs; where a number does not fit into 1,472 bits the Python function does that list of steps.

**Where the numbers come from**: `data/windows.tsv.zst` has one line a window: name, place in the lists, side, sub-box, centre and half widths over 2^80, the range of the slab, the kind of the first division, the labels, the exact range where it was cut in another way, the family of tail formulas and the number of tests a file. `data/boxes.tsv.zst` has the root tubes (each stands in the proof as a theorem of its own, modules `K03HGK3.TightBK4.S1..`), `data/records.tsv.zst` the records of the cells, `data/ebq8t`, `data/ebq8u` the tail formulas, `data/trees` the first divisions, the other files the lists of steps of the rows.

**Does it repeat to the byte?** Yes. The search has no random choice; all numbers are whole numbers over 2^80, floating point only chooses where to divide. All 383,587 files were written by this folder and compared with the published list of SHA-256 sums: every one is the same (the `WM` files with the old line). Another version of Python or another processor could, in principle, choose another division; then the window is still closed, by other boxes, with the same names and statements.

**One line is not as it was compiled (neutral head)**: in the head of the `WM` files (line 10) a folder name in front of a program's name was taken out; the number of lines is the same. So the text of these files has another SHA-256 than the published list, and the compiled file differs in this stored comment only: every constant, statement and proof is the same. `SUMS_OF_WM_FILES.tsv.zst` has the SHA-256 of all 30,353 texts as this folder writes them; with the old line put back every one of them has the SHA-256 of the published list.

**What the theorem of a window says** (`kill`): Every end of a curve of solutions whose gauge point lies over the box and the root tube that the file names, with a real positive ratio r_K = m4/m0 whose square root lies in the range of the slab, in the sign class Mono (GBRestQ.MonoGP3n) and with its label in the list of the file, satisfies GBR9.Red9At; three kinds of ends (AnyIso, MonoACond, EqCubesAt) are left out. The definitions stand in the library.

**What `make.sh` reads**: only this folder (`INPUTS.tsv`: none).

**What Lean reads while it compiles these files**: only the files that they import. Options that stand in no text: `--threads=1 -DElab.async=false`. One file needs 3 to 15 GB of memory.

**Not made by this folder** (`MAP.tsv`): 9,630 files of the family go out as texts (windows whose first division was made by hand, the windows over finer tubes `S1T`, the closing file of a box that was cut in two), and 8 files belong to the library. `texts.list` has the names of the texts, one a line; the packs of this folder hold them, and `TEXTS.tsv.zst` beside the packs says for each its SHA-256 and its pack. In 1,464 of these texts, too, a folder name in the head was taken out; nothing else of them is changed.

The head comments that the programs write name the programs of that time; they are part of the texts.
