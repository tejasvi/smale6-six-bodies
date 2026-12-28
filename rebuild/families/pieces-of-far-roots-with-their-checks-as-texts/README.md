# pieces-of-far-roots-with-their-checks-as-texts

31,957 modules of the package `NF2A`, as Lean texts: all short files of the package. The large ones, `NF2A.<box>.R<i>RecV1` with the numbers themselves, are written by the program in the folder `class-records-from-box-and-root`; every file here stands on one of them.

A name says which box of masses it belongs to (`B23o64x107o256x..`, a corner written as fractions, `o` for the bar) and which root over this box (`R1`, `R2`, ..). For each root the tubes are tested in the kernel, a few tubes a file, the tests are put together to one piece (`piece`, under the condition `hK`, that there are 120 tubes), and a table of keys prepares the joins with the neighbours.

**Why texts.** They are 305 MB plain and pack to 40 MB. A program printed them out of the same records as the large files.

**Compiling.** Lean 4.35.0, `--threads=1 -DElab.async=false`, the folder of the texts given as root. Lean reads no other file and starts no program. 30,734 texts have the SHA-256 of the list of sources; the other 1,223 have a shorter stored head, see below.

**Stored heads.** The heads `/-! .. -/` name the program that printed the text and the name of the record it came from; they are part of the compiled file. In 1,223 of the files `NF2A.<box>.R<i>V1` the head named the record by the name of a file of ours; this name was taken out, the number of lines stays and nothing else is changed. So these texts, and the files that Lean compiles from them, have another sum than ours: `data/new_sums.tsv` gives for each the sum of the text here and the sum of the text as it was compiled.
