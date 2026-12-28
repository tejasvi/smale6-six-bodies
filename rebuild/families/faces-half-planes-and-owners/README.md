# Faces, half planes and owners of a band

Facts that decide to which record a point belongs, for the band of one region.

These are texts, not a program: 15,227 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. They stand below `RCCOV1L.NPBPM.AllV5` and `RCCOV1L.NPBMP.AllV4` and `D3ASM1.Stage.PBV1`.

## Kinds of files

* 2,316 files `PPBFace1\.NPB\.OwnT\..*`: the owners of one group of band records, in the form that the covering theorem reads.
* 9,819 files `PPBFace1\.NPB\.BH\..*`: the half-plane lemma of one band piece: its last unknown stays on one side of a line.
* 840 files `PPBFace1\.NPB\.Rot\..*`: the groups of a block of band records after a rotation.
* 2,252 files `PPBFace1\.(?!NPB\.OwnT\.|NPB\.BH\.|NPB\.Rot\.).*`: face pieces, their tests and the glue between the files above.

## Size

Small texts, 1 to 270 kb before packing.

## What Lean reads while it compiles such a file

Nothing but the imported modules.
