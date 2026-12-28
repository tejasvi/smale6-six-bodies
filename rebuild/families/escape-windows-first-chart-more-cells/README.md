# Windows of the first chart in which a pair of bodies escapes: 5,363 more

This folder writes 27,175 Lean files of the proof (names `CS1H1W1.W.L<line><N or R>.B<i><j>.<window>. ..`), byte for byte as they were compiled but for one line in the last file of each window (see below). They belong to other lines of the first chart than the ones in the folder `escape-windows-first-chart`; the two programs and the form of the tables are the same as there, so that each folder works alone.

    bash make.sh MODULE OUT

writes the Lean text of `MODULE` below `OUT`, and with it all other files of the same window, because they are made together:

* `S1`: the box of masses, the tube around the root, the range of the slab, and the first division of the box into eight (`program/window_stage_one.py`);
* `E.Data`, `E.C0`, (`E.C1`, `E.C2`,) `E.Hok2`: the cover of the window by smaller boxes with one test each, as numbers and as checks that Lean's kernel computes (`program/window_cover.py`, then `program/share_steps.py`, which only shortens the spelling);
* `WM`: the theorem of the window, `kill`, out of a form (`program/WM_TZI_v1.lean`): every end of a curve of solutions whose gauge point lies over the box and the root tube that the file names, with a real positive ratio r_K = m4/m0 whose square root lies in the range of the slab, in the sign class Mono (`GBRestQ.MonoGP3n`) and with its label in the list of the file, satisfies `GBR9.Red9At`; three kinds of ends (`AnyIso`, `MonoACond`, `EqCubesAt`) are left out.

**Reads nothing outside of this folder.** **Needs**: bash, awk, zstd, Python 3.9 or later without further packages. Nothing is fetched, no path is fixed. Each call works in a folder of its own below `OUT/.work` and moves the finished texts to their places, so calls may run side by side into one `OUT`, also for the same window; `OUT/.work` can be deleted when no call runs.

**Time**: 20 to 60 seconds a window on one free processor, some 60 processor hours for all. Memory: 2 GB.

**Where the numbers come from**: `data/windows.tsv.zst` has one line a window: name, place in the lists, side, sub-box, centre and half widths over 2^80, the range of the slab, the kind of the first division, the labels, the exact range, the family of tail formulas and the number of tests a file. `data/boxes.tsv.zst` has the 586 root tubes (each stands in the proof as a theorem of its own, modules `K03HGK3.TightBK4.S1..`), `data/records.tsv.zst` the 152 records of the strips, `data/ebq8u` and `data/ebq8t` the tail formulas, `data/trees` the first divisions, the other files the lists of steps of the rows. All together 0.4 MB of numbers of these windows, in place of 1.7 GB of packed texts.

**Does it repeat to the byte?** Yes. The program has no random choice; all numbers are whole numbers over 2^80, floating point only chooses where to divide. All 5,363 windows were written again with this folder, 27,175 files, and every file had the SHA-256 of the published list (the `WM` files with the old line, see below). Python 3.13 and 3.14 give the same texts. Another version of Python or another processor could, in principle, choose another division; then the window is still closed, by other boxes, with the same names and statements.

**One line is not as it was compiled (neutral head)**: in the head of the `WM` files (line 10) a folder name in front of a program's name was taken out; the number of lines is the same. So the text of these 5,363 files has another SHA-256 than the published list, `data/new_sums.tsv.zst` gives both (all 5,363 were compared, with the old line put back), and the compiled file differs in this stored comment only: every constant, statement and proof is the same.

**What Lean reads while it compiles these files**: only the files that they import. Options that stand in no text: `--threads=1 -DElab.async=false`.

The head comments that the programs write name the programs of that time; they are part of the texts.
