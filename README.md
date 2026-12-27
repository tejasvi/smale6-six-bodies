# Packs of Lean texts

The release `texts-v1` of this repository holds packs of Lean texts for the formal proof in "Finiteness of central configurations of six bodies in the plane for all positive masses". Each pack is a tar archive, compressed with zstd (`zstd -dc --long=31 PACK | tar -x`). The path of a text in a pack is the name of its module.

The branch `main` holds the statement of the theorem, the parts of the proof that a reader can check first, the map of all files of the proof, and the folder `rebuild` with a program that finds the text of any file, compiles it with everything below it, and compares the result.
