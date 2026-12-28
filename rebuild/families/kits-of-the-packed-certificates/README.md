# Kits of the packed certificates

119 Lean files, most of them written by hand, that the files of the folders `certificates-in-two-field-widths` and
`certificates-in-two-field-widths-part-two` import: 46 of TM2GK, 33 of SPS13LO, 21 of RKC1 and 19 of RKBOX1. They stand in a folder of
their own because it is small: whoever needs only one of them does not have to fetch the large tables of the other two.

They define the packed form of a certificate (signed fields of two widths in one natural number), the test that the kernel runs on it
(a Krawczyk test in packed whole numbers), and the theorems that lead from the answer of this test to the statements about solutions
in a box (CertOK, CertOK0, CertAOK, CertAOK0 and those of the other charts). The kits of SPS13LO, RKC1 and RKBOX1 add the corner chart, its
covers and joins; some of their theorems hold under named premises, which other files prove.

    bash make.sh MODULE OUT          one text, at OUT/<its path>.lean
    bash make.sh all OUT             all texts

The program prints saved texts, byte for byte (grade A), and holds each one against its SHA-256 before it writes it. All 119 were written
and compared. It is the program of the two folders above; the texts of this folder hold no long numbers. It reads nothing from outside of this folder.

* `program/print_texts.py`, `program/tables.py`   the program;  `program/make_data.py`  how the tables were made
* `data/index.tsv.xz`   module, book, SHA-256;  `data/books.tsv`  book, bytes, SHA-256;  `data/*.book.xz`  the texts

Python 3.9 or later, standard library only (tried with 3.13 and 3.14); a fifth of a second for a text. Our files were compiled with
`--threads=1 -DElab.async=false`.

Comments name programs and makers by their short names, as in the compiled files. In 11 files the stored head (`/-! .. -/`) named a file with its whole path, a
clock time, a machine or a row of an internal list; these words are left out, no line of Lean code is touched, and all code
stands on the same lines as before. The compiled files keep the head, so these 11 differ from ours there. `data/new_sums.tsv` gives, for
each of them, the sum of the published list and the sum of the text as it is written here.
