# Assembly of the stages of one part

Interface, lemmas and glue that join the pieces of other families, partly written by hand, partly by some twenty small programs.

These are texts, not a program: 2,844 Lean files, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, `MAP.tsv` says what each kind of file states. They stand below `RCCOV1L.NPGPM.TopV14` and `RCCOV1L.NPGMP.TopV14` and `RGK1.D3R4CertsRNXV1`.

## Kinds of files

* 919 files `D3ASM1\.NPGS\.(?:N|F|FT|FTb)\..*`: some hundred owners of records as one proposition (a definition).
* 670 files `D3ASM1\.NPGS\.(?:NP|FP)\..*`: the proof of such a proposition from the modules of the records.
* 70 files `D3ASM1\.StripS\..*`: forty strip pieces as one proposition (a definition).
* 68 files `D3ASM1\.StripP\..*`: the proof of such a proposition.
* 761 files `D3ASM1\.PPLeaf[A-Za-z0-9]*`: the route groups of one leaf of records as one object for the cover.
* 356 files `D3ASM1\.(?!NPGS\.(?:N|F|FT|FTb|NP|FP)\.|StripS\.|StripP\.|PPLeaf[A-Za-z0-9]*$).*`: interface, covers, lemmas and glue; the last ones are the stages of the part (names D3ASM1.Stage..).

## Size

Small texts, 1 to 270 kb before packing.

## What Lean reads while it compiles such a file

Nothing but the imported modules.

## Heads

The stored heads of the files `D3ASM1.NPGS.*` and `D3ASM1.Strip*` end in the words "on" and the name of a machine; a neutral line may take their place (stored head changed).
