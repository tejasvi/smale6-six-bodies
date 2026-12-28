# Small families as texts

37,665 Lean files in 1 family, all names in `texts.list`; in the first column of the table a `#` stands for any number. They were printed by programs out of tables of numbers that a search had found; as texts they are small, so they go out as they are.

| family | files | compiled file, packed (KB) | what a file says |
|---|---|---|---|
| `JK#IsoB` | 37,665 | 16 | records near the isosceles masses: the kernel's tests of their leaves (recForms0OK, leafCheckT, leafCheckHT) and their numbers; a block of a leaf with a real mass ratio belongs to an isosceles triangle (BlockDeadIsoK); and closed sets: no end of a curve of solutions in the sign class Mono, with m0/19 <= m4 <= m0 and m0/m5 above a stated bound, has its point in the stated set, apart from three kinds of ends that other files treat (RG.RestBoxKillAll) |

## Size

The texts were not measured. The compiled files hold the same numbers and pack to 0.6 GB together; the texts are expected to stay below that.

## Compiling

Lean 4.35.0. The options were not collected: the usual one stands in `MAP.tsv` with a question mark. Which files the finished proof uses, and by way of which others, stands in the fourth column of `MAP.tsv`.

## Stored heads

Where a text begins with a comment `/-! .. -/`, the compiled file holds the same comment; it names at most the program that printed the text.
