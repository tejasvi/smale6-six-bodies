# Tubes near the equilateral triangle

This folder writes all 27,363 Lean files of the package `C0DZK`. They are used in input 33, below the last theorem `D3ASM1.LastThmR23`.

## What the files say

The equations are those of the central configurations of four bodies with masses 1, `m1`, `m2`, `m3` (the last three at least 1), taken over the complex numbers: ten polynomial equations in ten unknowns. The unknowns are the squared distances `R_ab` of the six pairs, in a suitable unit, and one number `d_a` for each body. The equations (Dziobek's form) say: `R_ab³ (1 + d_a d_b)² = 1` for every pair, the sum of all `m_a d_a` is 0, and the sum of `m_s d_s R_ps` over the three other bodies `s` is the same for all four bodies `p`.

The parameters of the chart used here are

`b = m1^(-1/6)`,  `c = m2/m3`,  `k = (m1/m2)^(1/3)`.

`b` may go down to 0, so the masses `m1`, `m2`, `m3` may be as large as one likes. As `b` tends to 0, the squared distances between these three bodies tend to the three different third roots of unity. In the limit the three bodies lie on one complex line and are the corners of an equilateral triangle in it: the quotient of two of its sides is a root of `a² + a + 1 = 0`.

A **box** is a product of three intervals of these parameters. A **tube** over a box consists of ten polynomials of degree 6 in `b`, `c`, `k`, the centres of the ten unknowns, and of radii.

| file | number | content |
|---|---|---|
| `C0DZK.<group>g<n>` | 20,831 | up to ten boxes. For each: the centre polynomials (`cenSt`), an approximate inverse of the derivative as polynomials of degree 3 (`ySt`), the radii (in `D`). Lean's kernel computes the contraction test on these whole numbers (`chkF`, `chk`). Hence `ok` and `o`: at every parameter point of the box the ten equations have exactly one zero in the tube, and it lies strictly inside. `k`: every zero of the original equations in the tube satisfies `TriHoldQ` (below) |
| `C0DZK.<group>b<n>` | 1,293 | one small box with its tube at a wall between two boxes. At a point of the wall this tube and the tubes of both neighbours lie one inside the other, so the neighbours follow the same zero |
| `C0DZK.<group>s<n>` | 4,569 | parts of a tree of cuts: every box in it and every wall between two boxes passed its test |
| `C0DZK.<group>T` | 669 | the whole tree: the boxes of a group fill one large box. `piece`: for all masses in the large box exactly one zero in the union of the tubes. `kill`: this zero satisfies `TriHoldQ` |
| `C0DZK.Z1319Gk620` | 1 | `TriHoldQ` for the zero of one box at a wall |

`TriHoldQ`: let `S` be the sum of the products of two masses over the six pairs, and `E` the same sum in which every product carries the weight `(1 + d_a d_b) R_ab` of the zero. Then the real part of `w E` is at most `S` for each of the three third roots of unity `w`.

## How to call it

```
bash make.sh C0DZK.K207Sg00 OUT        # one file, two seconds
bash make.sh all OUT 16                # all files, 16 processes side by side: about three processor hours, 28 GB
```

It needs Python 3.8 or later without further packages, a C compiler (`cc`, or `CC=...`) and the program `zstd`. `PYTHON=/path/to/python bash make.sh ...` takes another Python. Nothing outside of this folder is read.

## How a file is made

`data/<part>.start.zst` holds for every box an approximate zero at its centre, `data/<part>.radii.zst` the radii, `data/<part>.text.zst` the frame of the text. `program/tube.py` carries the zero by Newton steps to 9 x 9 x 9 points of the box, fits the polynomials, inverts the derivatives, fits these too, and rounds everything to multiples of 2^-64. `program/cells.py` puts the numbers into the frame. The trees (`s`, `T`) hold no such numbers; the parts whose name begins with `t` keep their texts as they are. Three files with 29 boxes (`C0DZK.CBHBMg00` to `CBHBMg02`), whose approximate zeros are not kept, stand there too. A radius of 1 or more stands in the frame.

Nothing of this has to be believed: Lean tests the numbers exactly. Where the boxes and the approximate zeros come from does not matter for the proof. They were found by dividing a box until the test passes; that search is not part of this folder.

## Same bytes

All 27,363 texts were written anew with this folder and held against the published list of SHA-256 sums: every one is the same.

The numbers come from double precision. The files were made with a matrix library on three kinds of processors, and the last digits depend on the kind: on the order in which a sum is added, and on which products are rounded alone. `program/numbers.c` does every such step in the order of each kind, and `data/fit.txt.zst` holds the constant matrices of the fit as each kind computed them; the first letter of a part (`a`, `b`, `c`) names the kind. So the texts do not depend on the processor or on a library; the processor only has to have a fused multiply-add instruction (nearly all since about 2013), because the C library may round some cases otherwise where it has to imitate it. For a few boxes an older rule holds, which keeps the first two steps outward in any case; the fifth column of `data/files.tsv.zst` names them.

The program holds every text against its sum. If one came out otherwise, for instance because a compiler fuses products that `numbers.c` keeps apart, it is written all the same, the program says so and ends with code 3. Such a text would state the same theorems.

The files keep the heads under which they were compiled. A head names the program that wrote the file first and its maker, because Lean stores it inside the compiled file.
