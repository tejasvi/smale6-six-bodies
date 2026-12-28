# Two sums of the content of a compiled Lean file

A compiled Lean file (`.olean`) holds more than its definitions, statements and proofs: comments, positions in the text, warnings with the path of the text, compiled code. So a
file that is compiled again from the same text often has another SHA-256 sum, although every proof in it is the same. The programs here make two short sums of what counts.

* **CONTENT**: every constant of the file with its name, kind, universe parameters, statement, value or proof, reducibility hint and safety; and the list of imports.
* **STATEMENTS**: every theorem and axiom of the file with its name and statement; a definition of the same file that a statement names is written out. The proofs do not count.

    bash content.sh FILE.olean                          # CONTENT <TAB> STATEMENTS

The lists `compare.*.tsv.zst` give both sums for each of the 152,435,735 files of the proof, so a file that was made anew can be compared without ours. `rebuild.py` does it by itself.
Each sum is 16 hexadecimal digits (64 bits) long: enough to see whether one's own file has the same content; it is not meant to withstand somebody who searches for two contents with
the same sum.

| file | contents |
|---|---|
| `SPEC.md` | how the sums are made, byte by byte |
| `program/content_sums.cpp`, `content_sums.hpp`, `main.cpp` | the program that made the lists (C++17, no library); some 100 MB a second |
| `program/ContentSums.lean` | a second program, written from `SPEC.md`, with Lean's own reader; `lean --run program/ContentSums.lean FILE.olean`; about a hundred times slower |
| `planted/` | 38 small changes and what each of them has to do to the two sums |
| `CHECK.md` | what follows when two sums agree, and what does not |

It reads files of Lean 4.35.0 (header version 2) on a machine of the byte order of x86-64 and ARM. Memory: about three times the file.
