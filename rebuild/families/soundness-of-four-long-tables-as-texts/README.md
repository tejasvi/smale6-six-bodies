# Soundness of four long tables, as texts

These are texts, not a program: four Lean files, 2.6 to 4.5 MB each. `texts.list` names them, `MAP.tsv` says what each of them states. Each text has its SHA-256 in the list of the Lean sources.

## What the files say

A checker of the proof computes with intervals along a fixed list of nodes (sums, products, square roots, logarithms, powers and shifts of complex numbers). A second module defines the list. Each file here proves, node by node, that the checker is sound: if the intervals of the inputs hold the true values, then every interval that it computes holds the true value too. Three files do this for one list each, with some 1,500 nodes. The fourth (`..WAdd_v1`) treats a list whose logarithms carry a certificate, for the case that the certificate is missing.

The compiled files are long, 100 to 200 MB each.

Many files of the same kind, for shorter lists, stand in other folders.

## Neutral head

The first comment of each text names the program that wrote it. Some words in it were taken out (a folder, short names of makers); the number of lines is the same and nothing else is changed. It is a plain comment and leaves no trace in the compiled file. `neutral_sums.tsv` gives for each module the SHA-256 of the text with the new comment, and behind it the one of the list.

## What Lean reads while it compiles such a file

Nothing but the imported modules.
