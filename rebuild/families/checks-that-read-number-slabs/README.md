# Checks that read their numbers from files

61,520 Lean files; 61,376 of them read files of numbers while Lean compiles them: 68,714 files, 8,904,283,333 bytes (packed 2.9 GB). Such a text alone cannot be compiled. This folder holds the texts and the files; `make.sh` lays both out.

## What the files say

| names | texts | what a text says |
|---|---|---|
| `PrefixLeg_*`, `W2Bulk3D_*`, `W3Bulk3D_*` | 54,568 and 1,829 | A slab is one large whole number that holds many certificates side by side. The kernel computes the test of every certificate in it, and it is true (`chunk_ok`), or the test of pairs of neighbouring certificates (`blk_ok_*`), or how the pieces and the ends of a leg of masses fit together (`Glue`, `ExitFiber`: `grp_sound`). |
| `FamsP_WP*` | 374 | Which tube of the next piece a certified tube goes over into (`grp_sound`). |
| `L1V44_W1ExitFiberV3_G*` | 24 | The tubes at the end of a leg of masses (`hTube`, `grp_sound`). |
| `L2_S3s012_*`, `L3_C210_*` | 2,383 | Four chains of tubes, each around one solution along a leg of masses: `G` one to four segments out of one slab, `B` up to sixteen such groups in a row, `Top` the whole chain. The 144 files `B` and `Top` (without `L3_C210_Top`) read no file and stand here so that the chains are whole. |
| `Full_R0*`, `R01_*`, `R02_*`, `PB1R06_*` | 1,966 | The leaves of a covering of one range of masses, many in one data file. For every number i the kernel computes the test of leaf i, and it answers yes (`get_ok`). |
| `L6CheckK.F4.*`, `L6Hand.F4.*` | 236 | The parts of one certificate that a polynomial vanishes wherever some others vanish, read from two files each part. |
| `L6Check.CellsB.Data.*` | 96 | Tables of cells, each table one whole number. |
| `X4.C143DetF*` | 24 | For one pattern of six signs: polynomials from files, one sum of products that the kernel computes, and out of it that the equations of this case contradict each other (`detf`). |
| `R3B.*` | 20 | Polynomials of a degenerate case, read from files, with identities between them and tests of a sign that the kernel computes. |

`MAP.tsv` names the theorem above each family.

## How it is used

    bash make.sh MODULE OUT
    bash make_many.sh NAMES OUT [PROCESSES]

write the texts to `OUT/<path of the module>.lean` and the files of numbers to the places below `OUT` where the texts look for them. START LEAN INSIDE `OUT`, for example

    cd OUT && lean -o PrefixLeg_L0_P0_V42_C0000.olean PrefixLeg_L0_P0_V42_C0000.lean

Two families, `X4` and `R3B`, name their files from the folder of the text (`DetF/p00/C1.txt` for `OUT/X4/DetF/p00/C1.txt`): the commands `tp_data%`, `bp_data%` and `ip_data%` look for them there. All the others count from `OUT`.

All 61,520 texts and all files can lie in one `OUT` at the same time: no name of a file is used twice. `make_many.sh` lays everything out in ten seconds with 32 processes (9 GB). It needs `bash`, Python 3.9 or later and `zstd`.

The commands that read a file (`natfile%`, `load_chunks`, `load_f4_cert`, `load_rec`, `tp_data%`, `bp_data%`, `ip_data%`) are defined in the library. A wrong file cannot give a false theorem: the kernel computes with the numbers that were read. The file would fail, or say something about other numbers.

## Folder

* `data/slabs-1.tar`, `data/slabs-2.tar`: the files of numbers. They are large and may lie outside of this folder; `DATA.tsv` says where, with their sums. `data/slabs-3.tar`: 1,926 small ones. Each is a plain tar of blocks (`b02.tar.zst`, ..), and in a block every file is kept as hexadecimal text; `program/lay.py` turns it back and compares the sum.
* `data/slabs_of_the_samples.tar.zst`: the few files that the samples read, so that they can be made without the large ones.
* `data/texts.tar.zst`: the 61,520 texts.
* `data/files.tsv.zst`: text, name of the file here, name that stood in the text, bytes, SHA-256 of the file, block. `-` where a text reads none.
* `data/new_sums.tsv.zst`: text, SHA-256 of the text that was compiled for the proof, SHA-256 of the text as it stands here.
* `names/`: the names, one list a family.

## Neutral head, neutral paths

No head or comment is changed. In 61,000 texts one word is: the path of the file. Many of them named it `slab_0000.bin`, the same name for different files in different groups; others looked for it outside of the folder. Now every file has one name in the whole release (`d04/04648.bin`), and in the text it has the length of the old one (`./` as often as needed, `//` where one letter was missing), so that every line and column stays and the compiled file is the same. The other 520 texts are those of the proof, byte for byte; their files keep the names that they always had (`data/f4k/..`, `data/allcells/..`, `X4/DetF/..`, `R3B/tok_..`).

## What was checked

* Every data file was held against the compiled file of the proof: the numbers in the file are the numbers that Lean read there.
* All 61,520 texts and 68,714 files were laid out by `make_many.sh` on two machines and have the sums of the two tables; every path in a text leads to its file.

## Versions

Lean 4.35.0, Mathlib at commit 56a005855ea1.

## What Lean reads while it compiles such a file

The files of numbers named above and the imported modules, which stand in the library, in this folder and in the folders of texts.
