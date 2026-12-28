# The form in which the compiled files are kept, and why their sums are not those that Lean writes

The list of the compiled files gives a SHA-256 for each file. It is the sum of the file as we keep it and as the kernel read it. Lean itself never writes this form, so a file that you compile from its text has another
sum, however right it is. The program here, `program/store.cpp`, turns a file that Lean wrote into the kept form. If its sum is then the published one, your file and ours are the same, declaration by declaration
and proof by proof.

## Why the files are kept in another form

Lean maps a compiled file into memory at an address that stands in the head of the file, and it computes this address from the name of the module. Among millions of files many of these address ranges overlap. Lean then has
to copy the file into memory and to move every pointer in it. So each file got an address range of its own, and what an import reads was put together at the front.

## What the program changes

1. The load address (bytes 80 to 87) and with it every pointer.
2. The order of the objects: first what an import reads, then the rest, both in the order in which Lean wrote them.
3. The data of Lean's code generator are left out, unless the file has code that runs when it is imported. These data are not part of any statement or proof.

Nothing else. Every declaration keeps its name, its statement, its value and its proof.

## How it is used

    g++ -O2 -std=c++17 -pthread -o store program/store.cpp
    ./store --sum FRESH.olean ADDRESS            the sum of the kept form, to be held against the published one
    ./store --list TABLE 8                       many files: name TAB file TAB address, one a line
    ./store FRESH.olean ADDRESS KEPT.olean       writes the kept form itself; Lean imports it like any other file

The address of each file stands in the published table of the load addresses. It was given out one after the other and cannot be computed. Measured: 0.01 seconds for a file of one
megabyte, 0.4 seconds for one of 48 megabytes, memory some three times the file.

## When the sums still differ

* The file as Lean wrote it depends on a few things that stand in no text: options of the command line (the column of the map), and, when Lean gave a warning, the path of the text, which Lean stores with the warning (about 4 percent of the files). Such a
  file differs from ours in these data only. The next step is then to compare the declarations themselves, one by one.
* A handful of files are kept exactly as Lean wrote them. For these the plain sum is the published one.

## How it was checked

* 480 files drawn evenly from the list of 152,435,735 files, from 325 families. For 302 of them, from 191 families, the file as Lean had written it could be had (its sum is the one that was noted when it was compiled).
  Stored at their addresses, 302 of 302 have the published sum. For the other 178 this test says nothing, because the file as Lean wrote it was not at hand.
* The same with 160 files of two small groups that were stored earlier than the others: 57 could be had as Lean wrote them, and 57 of 57 have the published sum.
* Seven further files as Lean had written them, six of them with definitions: 7 of 7 have the published sum.
* 44 files that were put together from compiled files (folder assembled-files), made anew from their parts: 44 of 44 are the published file after storing, byte for byte. 31 of them hold definitions, and in 30 of them Lean had
  left names of compiled code (in one more than 5,000), which the kept form leaves out.
* `planted/test.sh` compiles two small files and asks eight questions with known answers, among them four that must be refused or must give another sum.
