import KT2

set_option autoImplicit false

/-!
# KBad.lean: planted wrong data, each kind of number changed once; the checker must refuse

`good`, `goodC`, `goodS`: three records of the trees as they are. Every other theorem changes one number: the verdict is `false`.
-/

namespace KSD.Bad

open KS

/-- a record of the tree of relation 1 in chart 1: modes ['2', '5', '5', '5'] -/
theorem good : runOk (lf1 1) 4 0x55a52a9 ⟨(-326954385408), (-1700807049216), 230854492160, 3758096384, 51539607552, 5368709120⟩ = true := by decide +kernel
/-- a leaf of mode 5 called mode 0 (root free tests) -/
theorem mode0 : runOk (lf1 1) 4 0x55a02a9 ⟨(-326954385408), (-1700807049216), 230854492160, 3758096384, 51539607552, 5368709120⟩ = false := by decide +kernel
/-- a leaf of mode 5 called mode 1 (sign tests) -/
theorem mode1 : runOk (lf1 1) 4 0x55a12a9 ⟨(-326954385408), (-1700807049216), 230854492160, 3758096384, 51539607552, 5368709120⟩ = false := by decide +kernel
/-- a leaf of mode 5 called mode 2 (F /= 0) -/
theorem mode2 : runOk (lf1 1) 4 0x55a22a9 ⟨(-326954385408), (-1700807049216), 230854492160, 3758096384, 51539607552, 5368709120⟩ = false := by decide +kernel
/-- a leaf of mode 5 called mode 3 (relation) -/
theorem mode3 : runOk (lf1 1) 4 0x55a32a9 ⟨(-326954385408), (-1700807049216), 230854492160, 3758096384, 51539607552, 5368709120⟩ = false := by decide +kernel
/-- a leaf of mode 5 called mode 4 (relation for large n) -/
theorem mode4 : runOk (lf1 1) 4 0x55a42a9 ⟨(-326954385408), (-1700807049216), 230854492160, 3758096384, 51539607552, 5368709120⟩ = false := by decide +kernel
/-- mode 6 is not allowed in a tree -/
theorem mode6 : runOk (lf1 1) 4 0x55a62a9 ⟨(-326954385408), (-1700807049216), 230854492160, 3758096384, 51539607552, 5368709120⟩ = false := by decide +kernel
/-- the last leaf is missing -/
theorem short : runOk (lf1 1) 4 0x5a52a9 ⟨(-326954385408), (-1700807049216), 230854492160, 3758096384, 51539607552, 5368709120⟩ = false := by decide +kernel
/-- one leaf too much -/
theorem long : runOk (lf1 1) 4 0x255a52a9 ⟨(-326954385408), (-1700807049216), 230854492160, 3758096384, 51539607552, 5368709120⟩ = false := by decide +kernel
/-- the depth is too small -/
theorem fuel : runOk (lf1 1) 2 0x55a52a9 ⟨(-326954385408), (-1700807049216), 230854492160, 3758096384, 51539607552, 5368709120⟩ = false := by decide +kernel
/-- the centre of the box moved by 1/8 -/
theorem centre : runOk (lf1 1) 4 0x55a52a9 ⟨(-189515431936), (-1700807049216), 230854492160, 3758096384, 51539607552, 5368709120⟩ = false := by decide +kernel
/-- the box is 8 times wider -/
theorem width : runOk (lf1 1) 4 0x55a52a9 ⟨(-326954385408), (-1700807049216), 230854492160, 3758096384, 412316860416, 5368709120⟩ = false := by decide +kernel
/-- a half width that cannot be halved -/
theorem odd : runOk (lf1 1) 4 0x55a52a9 ⟨(-326954385408), (-1700807049216), 230854492160, 3758096384, 51539607553, 5368709120⟩ = false := by decide +kernel
/-- the relation 5 has no modes above 4 -/
theorem rel : runOk (lf1 5) 4 0x55a52a9 ⟨(-326954385408), (-1700807049216), 230854492160, 3758096384, 51539607552, 5368709120⟩ = false := by decide +kernel
/-- a record of chart 3, relation 4, T > 0: modes ['2', '3', '5', '5'] -/
theorem goodC : runOk (lfC false false 4) 5 0x553992a ⟨103079215104, 1408749273088, 316753838080, 103079215104, 240518168576, 5368709120⟩ = true := by decide +kernel
/-- the same record read in chart 4 -/
theorem chart : runOk (lfC true false 4) 5 0x553992a ⟨103079215104, 1408749273088, 316753838080, 103079215104, 240518168576, 5368709120⟩ = false := by decide +kernel
/-- a record of the tree for `T > 0` read with `T < 0` -/
theorem eps : runOk (lfC false true 1) 4 0x3393398 ⟨515396075520, 1529008357376, 306016419840, 103079215104, 120259084288, 5368709120⟩ = false := by decide +kernel
/-- the box of the kite x2 = 1.73226 (four signs against the order four condition) -/
theorem goodS : runOk (lfS 7 1 2) 2 0x7 ⟨(-46976204800), (-259107323904), 245891072000, 1879048192, 201326592, 20971520⟩ = true := by decide +kernel
/-- the constant `sc` with the wrong sign -/
theorem spotS : runOk (lfS 7 (-1) 2) 2 0x7 ⟨(-46976204800), (-259107323904), 245891072000, 1879048192, 201326592, 20971520⟩ = false := by decide +kernel
/-- the last signs with H /= 0 fail at this kite -/
theorem spotM : runOk (lfS 7 1 2) 2 0x5 ⟨(-46976204800), (-259107323904), 245891072000, 1879048192, 201326592, 20971520⟩ = false := by decide +kernel
/-- the box moved by 1/64 in tau3 -/
theorem spotC : runOk (lfS 7 1 2) 2 0x7 ⟨(-46976204800), (-259107323904), 263070941184, 1879048192, 201326592, 20971520⟩ = false := by decide +kernel

end KSD.Bad
