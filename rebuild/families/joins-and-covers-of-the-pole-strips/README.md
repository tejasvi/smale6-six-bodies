# Joins, covers and small files of the strips at the pole of the pair

**Texts in place of a program**, 12,212 modules, names in `texts.list`, some 500 MB packed (sorted by name, long window). Every text has the checksum of the list of the proof. They stand beside the program of the folder `pole-strip-pieces`, whose pieces they join.

| modules | files | what they are |
|---|---|---|
| `C1PD1.TL.NAME.Dat`, `.P..`, `.Cov`, `.Full`, `.FullT` | 5,992 | one stored tube whose box reaches `t = 0`: its parts as data, the parts that the tube itself closes (up to eight a file), the covering (open parts stand in it as hypotheses), the closing as a whole (`.Full`: from outer mass 10^4 on, `.FullT`: for every outer mass) |
| `C1PY.G` | 1,212 | one line of a covering from its pieces, for every outer mass |
| `C1PD1.S0` | 1,212 | a piece `C1PD1.SX` of the same name for every outer mass, from the same data |
| `C1PD1.TY` | 1,170 | a stored tube as data for the tests on parts of its box |
| `C1PD1.SG`, `C1PD1.SG0` | 722 | one line from its pieces, from 10^4 on / for every outer mass |
| `C1PD1.SW` | 490 | one line: a root of the pair closed on halves of the box of the line by a sharp size test or the phase; parts at small `t` stand in it as hypotheses (long: 2.4 MB each) |
| `C1PD1.SU`, `C1PD1.SUT` | 386 | one line with a double root in its box or next to it, closed through finer boxes, from 10^4 on / for every outer mass |
| `C1PD1.GPO` | 12 | the box round one special point, closed from 10^4 on, on one eighth of a stored tube |
| `C1PD1.SX`, `C1PD1.SXT` | 1,016 | 508 pieces with their tubes whose texts have an older form of the head |

**Words.** "From outer mass 10^4 on" is the statement `RLF1.LeafCloseDXrG (10 ^ 4) ..`: the two outer masses `m0 + m4` are at least 10^4 times the other four together. "For every outer mass" is the same statement with 0 in place of `10 ^ 4`. Both stand in the window `19 m0 <= m4` of that definition (`DBE.DEWinHr`).

**Why texts.** The joins are short and are written from lists of names; the long ones (`C1PD1.SW`) and the older pieces were written by earlier forms of programs. The options of the command line are `--threads=1 -DElab.async=false`. Lean reads nothing but the imports.

**Heads.** The stored head comments name the maker and the program file of that day; they are part of the compiled file and stay as they are.
