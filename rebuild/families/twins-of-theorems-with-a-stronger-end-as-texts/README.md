# Twins of theorems with a stronger end: as texts

6,290 Lean texts of the family `OrderEFG1`, used in input 33: theorems of other families once more with a stronger end: no core at all lies in the part of the region, a degenerate one neither (`KillAll`; the first theorems exclude the nondegenerate ones only, `Kill6`). They are texts, not a program, each with its SHA-256 in the list of the Lean sources. `texts.list` names them, one a line, sorted. Fifty-nine more modules of this family stand in the library.

## What Lean reads while it compiles

The texts are short: most of them call commands of the library that copy the proof of a theorem of an imported module and put another last test in place of the old one. They need the compiled modules that they import, no other file.

## Why texts and not a program

They were written by many small programs, a few files each.

## Size

2.5 KB a text plain and .15 KB packed together (measured on 600 texts of the main kinds), so about 1 MB in all.
