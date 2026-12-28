# What is shown when the sums agree

Call: `./store --sum FRESH.olean ADDRESS`, or `./store --list TABLE [THREADS]` for many files. `planted/test.sh` shows that the program works on your machine (last line: ALL 8 AS EXPECTED).

SHOWN when the sum is the published one: the file that you compiled holds the same declarations as the file that the kernel read, each with the same name, statement, value and proof, the same imports in the same order, and
the same lists of axioms. The two files in the kept form are the same to the byte.

NOT SHOWN: that the declarations are right. That is the work of Lean's kernel, which has to read your file or the kept one. The program also does not compare what it leaves out, the data of Lean's code generator.

When the sums differ, nothing is shown to be wrong yet; README.md names the usual reasons, and a comparison of the declarations decides.

A fault of this program can make a right file look different. It cannot make a wrong file look right, because the sum that comes out has to be the published one.
