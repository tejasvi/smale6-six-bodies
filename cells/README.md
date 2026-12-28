# The list of the 91,273 cells

At an end of a curve of central configurations the orders of the coordinates and distances lie in exactly one cell
(Section 3 of the paper). Every end at which the product of the distances does not tend to zero, that is, the sum of
the fifteen exponents is not positive, lies in a cell of this list. The list belongs to the earlier paper on generic
masses (doi:10.5281/zenodo.23720035); the programs that make it, with a certificate for every branch that they give
up, are in the repository of that paper, https://github.com/tejasvi/smale6-six-bodies-generic-v4. In the formal proof
of the main theorem Lean's kernel checks that every such end lies in a cell of this list, and checks certificates for
the excluded cells (`fused_tables` in `../closing-text`).

The letters: the position of body k relative to the center of mass is a complex number z_k, and w_k is its complex
conjugate, treated as a variable of its own; z_kl = z_k - z_l, w_kl = w_k - w_l, and p_kl is the inverse of the
distance of k and l. The masses are m_k, their sum is M, and E is the constant value of the potential sum m_k m_l p_kl
on the curve.

| file | content |
|---|---|
| `CELLS.tsv.gz` | one line for each cell: its two trees, the terms of least exponent, and the short reason that excludes it, if there is one |
| `H.tsv.gz` | the polynomials h of the 1,928 certificates |
| `OTHER_CELLS.tsv` | the 5,792 cells outside the nine diagrams of Table 1 of the paper that no short reason excludes, each with the reason of Section 4 and the theorem of the full proof that excludes it |
| `count.py` | counts the numbers of Section 3 and the reasons of Section 4 of the paper from these files (Python, standard library, about a second) |

## Columns of `CELLS.tsv.gz`

* `class`, `diagram`: number of the class in the files and of the diagram in the list of Chang and Chen (folder
  `dictionary`), `-` if the class is not on that list. The bodies are numbered 0 to 5 as in the files.
* `cell`: number of the cell in its class.
* `tree_z`, `tree_w`: the inner nodes of the two trees other than the root. A node is given by the points below it:
  the bodies 0 to 5, and O for the center of mass. So `25O 0125O` says that z_2, z_5 and 0 are closer to one another
  than to z_0 and z_1, and these five closer to one another than to z_3 and z_4.
* `on_the_leaf_of_O_z`, `on_the_leaf_of_O_w`: `=3O` says that body 3 lies on the leaf of O, that is, z_3 (or w_3) is
  identically zero.
* `least_terms`: the terms of least exponent in fourteen identities. `z3` is the equation z_3 = sum of m_l Z_3l of
  body 3, with Z_kl = p_kl^3 z_kl, `w3` the same in w; `U` is the equation sum m_k m_l p_kl = E, and `I` the equation
  sum m_k m_l z_kl w_kl = M E.
* `reason`: `single` if an identity has a single term of least exponent everywhere on the cell; `certificate` for a
  further cell with an identity sum c_i f_i = h(m), in which the f_i are leading equations of the cell; `none` for the
  43 cells without either.
* `identity`, `term`: the identity and its single term. `S w 345` is the sum of the w-equations of the bodies 3, 4, 5,
  in which the forces between them cancel; `T 034` is the total torque on the bodies 0, 3, 4, and a term `z0 w1` of it
  stands for p_01^3 z_0 w_1; `J` is the equation sum m_k z_k w_k = E, and `E` its constant term.
* `certificate`: the number of the certificate, the first column of `H.tsv.gz`.

## Columns of `H.tsv.gz`

The polynomial h is written in the masses m0 to m5. If the second column names a mass, that mass is set to 1. If all
coefficients of h have the same sign, h(m) = 0 has no solution with positive masses, and the cell is excluded. The
certificates themselves, that is, the f_i and the c_i, are in the repository named above.

## Columns of `OTHER_CELLS.tsv`

* `class`, `diagram`, `cell`: the cell, as in `CELLS.tsv.gz`.
* `reason`: the reason of Section 4 of the paper ("The cells outside the nine diagrams"). `diagram excluded as a
  whole` for the diagrams 18, 19, 27, 36, 77, 81 and 89; `conjugation` if a body lies identically at the center of
  mass in one color and not in the other; `balanced triangle`; `energy`; `combination` of these arguments with the
  equations of the next order, and `combination, with a computation` for the seven cells among them that need one;
  `balance of the ends` for 26 cells of the diagrams 30 and 43, whose exponents have a type that cannot belong to the
  only ends of a curve.
* `theorem`: the theorem of the full proof that excludes the cell. The theorems `L8.Final.Dispatch.DispC4P1.ec_4_1`
  and so on stand, with few exceptions, in the modules `J13.DispC4P1_l6e8_v1` and so on of the list of files, and
  `ec_4_1` means class 4, cell 1. `classLevel_0` excludes all cells of class 0.

## The numbers of Sections 3 and 4

```
python3 cells/count.py
```

prints

```
cells                                                                           91,273
classes that have cells                                                             69
cells with an identity that has a single term of least exponent                 52,432
further cells with an identity sum c_i f_i = h(m)                               38,798
   certificates                                                                  1,928
   among these cells: all coefficients of h have the same sign                  18,220
cells with neither                                                                  43
excluded for one of the two short reasons                                       70,652
left                                                                            20,621

cells left, by diagram of Chang and Chen
   7                                                                             7,942
   11                                                                            6,529
   47                                                                               70
   58                                                                                9
   88                                                                                9
   98                                                                               49
   29                                                                               81
   66                                                                               77
   94                                                                               63
   the others                                                                    5,792

reasons for the others
   diagram excluded as a whole                                                   1,128
   conjugation                                                                     477
   balanced triangle                                                             3,134
   energy                                                                          376
   combination                                                                     644
   combination, with a computation                                                   7
   balance of the ends                                                              26
```
