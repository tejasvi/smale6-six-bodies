# Small families as texts

37,595 Lean files in 5 families, all names in `texts.list`; in the first column of the table a `#` stands for any number. They were printed by programs out of tables of numbers that a search had found; as texts they are small, so they go out as they are.

| family | files | compiled file, packed (KB) | what a file says |
|---|---|---|---|
| `Q#AB` | 8,940 | 22 | one tube over a closed set of masses: the tube facts, exactly one solution over every mass, a local bound, and an exclusion criterion for each solution (NKTubeK) |
| `Q#AW` | 12,452 | 16 | one tube over a closed set of masses: the tube facts, exactly one solution over every mass, a local bound, and an exclusion criterion for each solution (NKTubeK) |
| `Q#RB` | 2,914 | 34 | one tube over a closed set of masses: the tube facts, exactly one solution over every mass, a local bound, and an exclusion criterion for each solution (NKTubeK) |
| `Q#SB` | 8,189 | 24 | one tube over a closed set of masses: the tube facts, exactly one solution over every mass, a local bound, and an exclusion criterion for each solution (NKTubeK) |
| `Q#SW` | 5,100 | 20 | one tube over a closed set of masses: the tube facts, exactly one solution over every mass, a local bound, and an exclusion criterion for each solution (NKTubeK) |

## Size

The texts were not measured. The compiled files hold the same numbers and pack to 0.8 GB together; the texts are expected to stay below that.

## Compiling

Lean 4.35.0. The options were not collected: the usual one stands in `MAP.tsv` with a question mark. Which files the finished proof uses, and by way of which others, stands in the fourth column of `MAP.tsv`.

## Stored heads

Where a text begins with a comment `/-! .. -/`, the compiled file holds the same comment; it names at most the program that printed the text.
