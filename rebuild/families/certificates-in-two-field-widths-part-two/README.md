# Certificates of small boxes in two field widths, part two

57,840 Lean files of four packages: RKBOX1 (28,220), SPS13LO (12,562), RKC1 (7,649) and SG7KC (9,409). They hold 1,358,660
certificates. The program is the one of the folder `certificates-in-two-field-widths`; this folder stands alone.

## What such a file is

36,950 files hold a list `Ds` of 1 to 60 certificates and one theorem for each of them, checked by the kernel (`decide +kernel`).

A certificate says: for all values of two parameters in a small box, the equations of its chart have exactly one solution in the
box of the root. That box is a rectangle for the real and the imaginary part of every unknown; its centre moves linearly with the
parameters. The predicate in the theorem `sound` (`soundL`) says what comes with it: CertAOK0 nothing more (seven equations of the
corner chart); CertAOK also that the kill tests of both sides hold in the whole box of the root, the second one at the partner
`negD`, in which some unknowns have the opposite sign; CertOK (six equations, SG7KC) that one kill test holds at the solution and
the other at its partner; CertOK0 with CertKA or CertKB only the claimed one.

The other files have no list of their own: tests on the numbers of certificates, covers and joins, and the kits. MAP.tsv says what each
kind proves; some of the joins hold under named premises, which other files prove. The 73 kit files have a small folder of their own,
`kits-of-the-packed-certificates`; this program writes them too.

One certificate is one natural number: signed fields side by side, the first ones `W1` bits wide, the rest `W2` bits, each field v
written as v + 2^(W-1). With m complex unknowns (6 or 7) and two parameters the fields are: the kind of the tests, the centre
and the half widths of the box, the centre of the root (real, imaginary), its radii (real, imaginary), the slopes of the root, an
approximate inverse of the matrix of derivatives, and the slopes of this inverse. All are whole numbers over 2^80; where the
head of the file says S = 40, the inverse and its slopes are kept in steps of 2^-40.

## What the program does

It PRINTS SAVED NUMBERS. It does not search them anew: the roots came from Newton steps and the inverses from ordinary floating
point, and their last digits belong to the run that made them. Nobody has to trust that search, because the kernel checks every
certificate.

    bash make.sh MODULE OUT          one text, at OUT/<its path>.lean
    bash make.sh all OUT 8           all texts, eight books side by side

Every text comes out byte for byte (grade A). Before it is written it is held against its SHA-256 in `data/index.tsv.xz`. All 57,840 texts
were made again from these tables and compared.

* `program/tables.py`       the form of the tables, both ways
* `program/print_texts.py`  what make.sh calls
* `program/make_data.py`    how the tables were made from the texts
* `data/index.tsv.xz`       module, book, SHA-256 of the text
* `data/books.tsv`          book, bytes, SHA-256
* `data/*.book.xz`          310 books with up to 256 texts each: the texts without their long numbers, and of every field its sign, its
  length and the binary digits below the leading one. Fields that came from floating point have at most 53 digits; the zeros
  below are not stored. Nothing is rounded. Long numbers of another form (RKC1.CA) are kept whole. A book is a text: every byte of the numbers is written as one letter (U+0100 to
  U+01FF).

The books take 2.3 GB, the texts 10.3 GB. The books lie in the tar files that `DATA.tsv` names. These belong into this folder
as they are: the program reads a book out of them, nothing has to be unpacked. Unpacked here into `data/` they work too. A few
small books lie here already, for the samples. The program reads nothing from outside of this folder.

## Versions, time, room

Python 3.9 or later, standard library only (tried with 3.13). The result does not depend on the processor. One text takes 0.3 to 1.3 seconds
(its whole book is read), all of them about 0.5 processor hours. Lean reads nothing but the imports while it compiles such a file: no data
file, no program. Our files were compiled with `--threads=1 -DElab.async=false`.

## Comments

The stored heads of the texts (`/-! .. -/`, `/-- .. -/`) name programs and makers of certificates by their short names. They stand in
the compiled files, so they stay.

In 192 files the stored head (`/-! .. -/`) named a file with its whole path, the clock time of a run, or a row of an internal list. Here the path is cut
down to the name of the file, and the clock time and the mention of that list are left out; no line of Lean code is touched, and all code stands on the same lines as before.
These texts have another SHA-256 than the ones we compiled, and so have their compiled files, which keep the head: `data/new_sums.tsv` gives, for each of them, the sum of the published list and the sum of the text as it is written here.
