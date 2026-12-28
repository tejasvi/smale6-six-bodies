# Certificates of small boxes in two field widths

106,831 Lean files of four packages: TM2GK (67,114), TM2GKDA (29,276), TM2GKH (8,963) and TM2GKC (1,478). They hold
8,011,573 certificates.

## What such a file is

A file holds a list `Ds` of 1 to 600 certificates and one theorem for each of them, checked by the kernel (`decide +kernel`).

A certificate says: for all values of two parameters in a small box, the equations of its chart have exactly one solution in the
box of the root. That box is a rectangle for the real and the imaginary part of every unknown; its centre moves linearly with the
parameters. Where kill tests are named, the first one holds at this solution and the second one at its partner `negD`, in which some
unknowns have the opposite sign; on the charts at the fold there is only the first. Which of these parts a file proves is said by the
predicate in its theorem `sound` (`sound0`, `soundL`): CertOK, CertOK0 (one solution, no kill test), CertOK0 with CertKA or CertKB (only
the claimed kill test), and the like for the other charts; MAP.tsv names them. The files above use this theorem, the definitions
`Ck` and `Dk` (certificate number i) and the theorem `kok`.

304 files (V at the end of the name) hold no numbers of their own: for certificates of the list of the same name they prove that
no state of the sign class "Mono" off the isosceles locus, with positive masses and a real energy above a bound (MonoAData),
belongs to the solution or to its partner (LOK4). "Mono" is a name for a class of signs; it says nothing about monotone
coordinates. The kit that the others import (46 files of TM2GK, written by hand) has a small folder of its own,
`kits-of-the-packed-certificates`; this program writes it too.

One certificate is one natural number: signed fields side by side, the first ones `W1` bits wide, the rest `W2` bits, each field v
written as v + 2^(W-1). With m complex unknowns (6, 8, 9 or 12) and two parameters the fields are: the kind of the tests, the
centre and the half widths of the box, the centre of the root (real, imaginary), its radii (real, imaginary), the slopes of the
root, an approximate inverse of the matrix of derivatives, and the slopes of this inverse. All are whole numbers over 2^80; where
the head of the file says S = 40, the inverse and its slopes are kept in steps of 2^-40.

## What the program does

It PRINTS SAVED NUMBERS. It does not search them anew: the roots came from Newton steps and the inverses from ordinary floating
point, and their last digits belong to the run that made them. Nobody has to trust that search, because the kernel checks every
certificate.

    bash make.sh MODULE OUT          one text, at OUT/<its path>.lean
    bash make.sh all OUT 8           all texts, eight books side by side

Every text comes out byte for byte (grade A). Before it is written it is held against its SHA-256 in `data/index.tsv.xz`. All 106,831
texts were made again from these tables and compared.

* `program/tables.py`       the form of the tables, both ways
* `program/print_texts.py`  what make.sh calls
* `program/make_data.py`    how the tables were made from the texts
* `data/index.tsv.xz`       module, book, SHA-256 of the text
* `data/books.tsv`          book, bytes, SHA-256
* `data/*.book.xz`          1,017 books with up to 256 texts each: the short frames of the texts, and of every field its sign, its length
  and the binary digits below the leading one. Fields that came from floating point have at most 53 digits; the zeros below are
  not stored. Nothing is rounded. A book is a text: every byte of the numbers is written as one letter (U+0100 to U+01FF).

The books take 9.7 GB, the texts 46 GB. The books lie in the tar files that `DATA.tsv` names. These belong into this folder
as they are: the program reads a book out of them, nothing has to be unpacked. Unpacked here into `data/` they work too. A few
small books lie here already, for the samples. The program reads nothing from outside of this folder.

## Versions, time, room

Python 3.9 or later, standard library only (tried with 3.13 and 3.14). The result does not depend on the processor. One text takes
0.6 to 2.2 seconds (its whole book is read), all of them about 2.4 processor hours. Lean reads nothing but the imports while it compiles such a
file: no data file, no program. A certificate with six unknowns takes the kernel about 8 seconds, a file 3 to 4 GB of memory. Our files were
compiled with `--threads=1 -DElab.async=false`.

## Heads

The stored heads of the texts (`/-! .. -/`, `/-- .. -/`) name programs and makers of certificates by their short names. They stand in
the compiled files, so they stay.

6,676 heads (all of TM2GK.ProdP and TM2GKH.ProdC10, 40 of TM2GKH.ProdF) named a list file with its whole path; here only the name of the
file is left, nothing else is changed. In three of the kit files two clock times and the name of a machine
are left out as well. No line of Lean code is touched. These texts have another SHA-256 than the ones we compiled: `data/new_sums.tsv`
gives, for each of them, the sum of the published list and the sum of the text as it is written here.
