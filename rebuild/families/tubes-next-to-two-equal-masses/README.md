# Tubes next to two equal masses

This folder writes all 4,497 Lean files of the package `RRPE`. They are used in input 33, below the last theorem `D3ASM1.LastThmR23`.

## What the files say

The equations are those of the central configurations of four bodies with masses `m0 = 1`, `m1`, `m2`, `m3`, taken over the complex numbers: ten polynomial equations in ten unknowns. The unknowns are the squared distances `R_ab` of the six pairs, in a suitable unit, and one number `d_a` for each body. The equations (Dziobek's form) say: `R_ab³ (1 + d_a d_b)² = 1` for every pair, the sum of all `m_a d_a` is 0, and the sum of `m_s d_s R_ps` over the three other bodies `s` is the same for all four bodies `p`.

The charts used here lie next to `m1 = m0`, with `m2 + m3` large; the difference of the first two masses and `1/(m2 + m3)` may tend to 0. `program/charts.py` holds the equations of the five charts (`TC2`, `TV2`, `TW2`, `TC3`, `TW3`) and gives `p`, `T` and `m` in the three parameters of each. There `m = m2 + m3`, `p = sqrt(m2 m3) / m` and `T = (m1 - 1) / (m1 + 1)`.

A **box** is a product of three intervals of the parameters of a chart. A **tube** over a box consists of ten polynomials of degree 6 in the parameters, the centres of the ten unknowns, and of radii.

| file | number | content |
|---|---|---|
| `RRPE.<group>c<n>` | 3,060 | up to eight boxes. For each: the centre polynomials (`cenSt`), an approximate inverse of the derivative as polynomials of degree 3 (`ySt`), the radii (in `D`). Lean's kernel computes the contraction test on these whole numbers (`chkF`, `chk`). Hence `o`: at every parameter point of the box the equations have exactly one zero in the tube, and it lies strictly inside. `k`, where it stands: every zero of the original equations in the tube satisfies `TriHoldQ` (below). The last boxes of a group are small ones at walls between two boxes; they show that the neighbours follow the same zero |
| `RRPE.<group>s<n>`, `RRPE.<group>m<n>` | 1,420 | parts of a tree of cuts: every box in it and every wall between two boxes passed its test |
| `RRPE.<group>T`, `RRPE.<group>U` | 9 | the whole tree: the boxes of a group fill one large box. `piece`: for all masses of the chart's region in the large box exactly one zero in the union of the tubes |
| `RRPE.J...`, `RRPE.P...`, `RRPE.S...` | 8 | joins: two trees hold the same zero at one mass point; the charts put together to one piece |

`TriHoldQ`: let `S` be the sum of the products of two masses over the six pairs, and `E` the same sum in which every product carries the weight `(1 + d_a d_b) R_ab` of the zero. Then the real part of `w E` is at most `S` for each of the three third roots of unity `w`.

## How to call it

```
bash make.sh RRPE.K53C2Vc304 OUT       # one file, two seconds
bash make.sh all OUT 16                # all files, 16 processes side by side: half a processor hour, 3 GB
```

It needs Python 3.8 or later without further packages, a C compiler (`cc`, or `CC=...`) and the program `zstd`. `PYTHON=/path/to/python bash make.sh ...` takes another Python. Nothing outside of this folder is read.

## How a file is made

`data/<part>.start.zst` holds for every box an approximate zero at its centre, `data/<part>.radii.zst` the radii, `data/<part>.text.zst` the frame of the text. `program/tube.py` carries the zero by Newton steps to 9 x 9 x 9 points of the box, fits the polynomials, inverts the derivatives, fits these too, and rounds everything to multiples of 2^-64. `program/cells.py` puts the numbers into the frame. The trees and joins hold no such numbers; the parts whose name begins with `t` keep their texts as they are.

Nothing of this has to be believed: Lean tests the numbers exactly. Where the boxes and the approximate zeros come from does not matter for the proof. They were found by dividing a box until the test passes; that search is not part of this folder.

## Same bytes

All 4,497 texts were written anew with this folder and held against the published list of SHA-256 sums: every one is the same.

The numbers come from double precision. The files were made with a matrix library on two kinds of processors, and the last digits depend on the kind: on the order in which a sum is added, and on which products are rounded alone. `program/numbers.c` does every such step in the order of each kind, and `data/fit.txt.zst` holds the constant matrices of the fit as each kind computed them; the first letter of a part names the kind. So the texts do not depend on the processor or on a library; the processor only has to have a fused multiply-add instruction (nearly all since about 2013), because the C library may round some cases otherwise where it has to imitate it.

The program holds every text against its sum. If one came out otherwise, for instance because a compiler fuses products that `numbers.c` keeps apart, it is written all the same, the program says so and ends with code 3. Such a text would state the same theorems.

The files keep the heads under which they were compiled. A head names the program that wrote the file first and its maker, because Lean stores it inside the compiled file.
