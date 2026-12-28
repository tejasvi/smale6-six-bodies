# Window kills of certified sets

This folder writes 18,827 Lean files, all modules `MUPOS1.EP.<batch>.M<k>` (input 3) in 26 batches, for the 13,621 records of
the search for the certified sets. A record is one certified set of the search: a box in two parameters, twelve polynomials of degree two in them, and radii. Its file proves

    theorem kill (η0 : ℝ) : RG.RestBoxKillAll (RCF2.F2FR.F2FRecBox .. ∩ MUPOS1.RRR.Wn η0 (1 / 100))

In words: take six masses and an end of a curve of solutions whose gauge point lies in the set of the record (`F2FRecBox`) and in
the window `Wn`. Unless it is one of the ends that other files treat (isosceles, the region `MonoACond`, equal cubes), it has the
property `GBR9.Red9At`, which is what the rest of the proof needs at these masses and this end. The window: the two masses m0 and
m4 together lie between η0 and 1/100 times the sum of the other four, neither is below 1/20 of m0 + m4, their ratio is at most 1,
and the point lies in the ordered region (`MonoG`, `GaugeMonoR`).

## How the proof is made

The window is cut into cells in the variable `t` (in units of 1/1024), and where that is not enough the box of the record is
halved. On every cell a fixed calculation (the cut program, `MUPOS1.PT..`, or `C2WS.cutWP` for the batch W3C) is carried out
with enclosures of order two, and one of two tests excludes a solution: a real part of one sign, or a segment that misses a
certified rectangle. The program does the calculation itself with the integers that Lean's kernel uses, chooses the
cells, and writes for every cell the enclosures that the kernel checks (`by decide +kernel`).

| batches | program | files of a record |
|---|---|---|
| N01 | `ea_emit_v3.py` | `M<k>`, a head `M<k>H`, one file `M<k>L<p>` a cell |
| N02 | `ea_emit_v4.py` | the same, eight cells a file |
| N03 to N18, Q01, Q02 | `ea_emit_v5.py` | also `M<k>B<u>`, what the cells of one box share; sixteen cells a file |
| N19, Q1A, Q1B, Q1C, R6N | `ea_emit_v5m.py` | one file |
| W3C | `ea_emit_w3.py` | one file |

`program/window_kills.py` takes the record out of `data/`, calls the program of its batch with the settings that were used (they
stand in the table `WAYS` at its top) and moves the files to their place.

## How to call it

```
bash make.sh MUPOS1.EP.Q1A.M3679 OUT       # all files of the record that the module belongs to
```

Five to fifteen minutes for one record on one core, 1 GB of memory; about an hour for one of the batch W3C. It needs Python 3.10
or later without further packages, and the program `zstd`. Nothing is read outside this folder.

With a C compiler (gcc 14 or later) a record takes some seconds, one of the batch W3C half a minute:

```
cc -O2 -std=gnu2x -shared -fPIC -o fast_windows.so program/fast_windows.c
FAST_WINDOWS=$PWD/fast_windows.so bash make.sh MUPOS1.EP.Q1A.M3679 OUT
```

`program/fast_windows.c` does the sums, products, reciprocals and square roots of the enclosures with the same whole numbers
(`program/fast_windows.py` calls it). Where a number does not fit into its 1024 bits, the Python functions do that one operation.

## The data

`data/records/<batch>.jsonl.zst`: one record a line with its number, the place it had in its file (both stand in the head
comment) and the numbers that the program reads. The records come from the search for the sets. `data/prog_*_c2.json` and
`data/CutW_v4_k10.json` are the cut programs; the json files in `program/` are fixed calculations of the kits.

## What repeats

The calculation uses integers and fractions only, so the text is the same on every machine. Neutral head: the head comments
(stored in the compiled files) lost the name of a machine in the file name of the record and the name of their maker, nothing
else; the number of lines is the same. `texts.sha256.tsv` holds the SHA-256 of all 18,827 texts with that head, made from the
texts that were compiled.
All 13,621 records, 18,827 files, were written once with this folder and `fast_windows.c`, each record as a reader calls it: every file
has the SHA-256 that `texts.sha256.tsv` gives for it. That took 56 hours of one core. 175 whole records drawn from all 26 batches were written
without the C program too, every file equal. On a plain Debian 13 (gcc 14.2, Python 3.13.5) the three samples came out the same.

`texts.list` names the 84 modules `MUPOS1.PairL.*`: short files that carry a batch over to the sets; they go out as texts.

`data/new_sums.tsv` has three fields: module, SHA-256 of the text as it was compiled, SHA-256 of the text as this folder writes it (with
the neutral head).
