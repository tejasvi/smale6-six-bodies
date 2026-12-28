# The far part of input 3: the test of sizes, its parts and its meaning, as texts

These are texts, not a program: files written by hand. They stand below input 3, by way of the joins of the far part of the core cells.

For a certificate of the far region, which describes one solution of a system of equations over a box in three real parameters, the kernel computes a test of sizes, `killG`. If it answers yes, every block that belongs to this solution, or to its partner under a change of signs, fulfils the size condition `HDP1.KL2.OK2` (theorem `certF_killG` of the module `FARK.KillG`): if the ratio of its last mass to its first is a positive real number, the last mass is in size at most 0.2528 times the sum of the sizes of the four masses, and the energy of the block lies below its Hoelder bound. Other files conclude from this that no end of a curve with m0/20 <= m4 <= m0 has such a block. The files here hold the test, its parts and the proof of what it means.

The 49,056 files that apply the test (`FARK.C..`) are written by the program of the folder `exclusions-over-certificates-of-the-far-region`, the finer certificates (`FARF..`, 44,915 files) by that of `finer-certificates-far-region`. The packs of this folder may still hold their texts.

## Kinds of files

* 63 files `(?!(?:FARK\.KillV2|FARK\.KindD|FARK\.KindT3|FARK\.LeafV2|FARK\.SplG|FARK\.SplS)$)FARK\.(?!C\.).*`: written by hand: the test killG, its parts and its meaning.

6 more files of the same families stand in the library part and are not repeated here: `FARK.KillV2`, `FARK.KindD`, `FARK.KindT3`, `FARK.LeafV2`, `FARK.SplG`, `FARK.SplS`.

## The texts

63 names stand in `texts.list`, one a line, sorted. Every text is held against the published list of SHA-256 sums of the Lean texts.


## Compiling

What Lean reads while it compiles such a file: only the files that it imports. No other program is started. Lean 4.35.0, Mathlib at commit 56a005855ea1.

Short names in the heads of the files are names of the first makers and their programs. They have no other meaning. They stay because Lean keeps such a head inside the compiled file.
