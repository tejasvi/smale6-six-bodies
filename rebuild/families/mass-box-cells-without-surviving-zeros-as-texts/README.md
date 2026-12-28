# Boxes of masses with the solutions near one root, all ruled out: as texts

2,601 Lean files whose texts go out as they are, in place of a program. `texts.list` has all names, one a line, sorted; `MAP.tsv` says for each kind what such a file proves.

## What they are

Input 33 follows the solutions of the ten position equations over small boxes of the three mass ratios. Where such a box and a box round one approximate solution are given, a file of these two packages shows that every solution in it is ruled out:

* `P1C3M1bKN.<cell>C<number>`: one piece of a cell. The file cuts the piece into a few boxes, each with an approximate root, a radius and the numbers of a test that the kernel evaluates; the theorems `cellKill` and `cellKillTube` say that every solution in the piece has one of the two excluding properties (`NKDSharp3.HMod.TH`).
* `P1C3M1bKC.<cell>C<number>`: the same for a set of masses inside a band (theorem `cellKillTube`).
* The files `P1C3M1bKS` above them walk over a tree of mass boxes and join the pieces; from there the way goes to the last step of input 33.

## Why texts and not the program

The programs that wrote them search their roots and boxes with floating-point numbers (numpy), and the last digits follow the kind of processor and the arithmetic library of the machine that ran them; three different settings were in use. The texts are few.

## Size

The 2,601 texts are 1.56 GB plain (the largest 14.5 MB) and 0.52 GB packed.

## Heads

The first comment of a text (`/-! .. -/`) names the program that wrote it, with its maker's short name and the date. It stays, because Lean keeps such a head inside the compiled file.

## Compiling

Lean 4.35.0. A file reads nothing but its imported modules and starts no program. The options were not collected; `MAP.tsv` has the usual one with a question mark.
