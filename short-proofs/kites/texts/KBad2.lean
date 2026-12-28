import KT2

set_option autoImplicit false

/-!
# KBad2.lean (written by a program): more planted wrong data: the relations 2, 3, 8, 9, chart 4, the last tests at the kites with `H = 0`

The theorems with `= true` are records of the trees as they are, every other one changes one thing and the verdict is `false`.
-/

namespace KSD.Bad2

open KS

/-- a record of relation 2: modes 3, 5, 5, 4, 4 -/
theorem good2 : runOk (lf1 2) 5 0x44855938a ⟨(-556198264832), (-489626271744), 238907555840, 15032385536, 25769803776, 2684354560⟩ = true := by decide +kernel
/-- a leaf of mode 5 on the curve called mode 3 (the relation fails) -/
theorem two3 : runOk (lf1 2) 5 0x44853938a ⟨(-556198264832), (-489626271744), 238907555840, 15032385536, 25769803776, 2684354560⟩ = false := by decide +kernel
/-- a leaf of mode 5 on the curve called mode 2 (F /= 0) -/
theorem two2 : runOk (lf1 2) 5 0x44852938a ⟨(-556198264832), (-489626271744), 238907555840, 15032385536, 25769803776, 2684354560⟩ = false := by decide +kernel
/-- a record of relation 3: three leaves of mode 5 -/
theorem good3 : runOk (lf1 3) 4 0x55598 ⟨(-785442144256), (-570156908544), 266422190080, 3758096384, 3221225472, 671088640⟩ = true := by decide +kernel
/-- one of them called mode 3 -/
theorem three3 : runOk (lf1 3) 4 0x55398 ⟨(-785442144256), (-570156908544), 266422190080, 3758096384, 3221225472, 671088640⟩ = false := by decide +kernel
/-- read as relation 4 -/
theorem three4 : runOk (lf1 4) 4 0x55598 ⟨(-785442144256), (-570156908544), 266422190080, 3758096384, 3221225472, 671088640⟩ = false := by decide +kernel
/-- a record of relation 8: four leaves of mode 5 -/
theorem good8 : runOk (lf1 8) 4 0x558558a ⟨(-496068722688), (-489626271744), 233538846720, 15032385536, 25769803776, 2684354560⟩ = true := by decide +kernel
/-- one of them called mode 3 -/
theorem eight3 : runOk (lf1 8) 4 0x558538a ⟨(-496068722688), (-489626271744), 233538846720, 15032385536, 25769803776, 2684354560⟩ = false := by decide +kernel
/-- one of them called mode 4 -/
theorem eight4 : runOk (lf1 8) 4 0x558548a ⟨(-496068722688), (-489626271744), 233538846720, 15032385536, 25769803776, 2684354560⟩ = false := by decide +kernel
/-- a record of relation 9 (P01 < 0): modes 2, 3, 3, 3 -/
theorem good9 : runOk (lf1 9) 4 0x33a3288 ⟨(-541165879296), (-670014898176), 268435456000, 60129542144, 51539607552, 10737418240⟩ = true := by decide +kernel
/-- relation 9 has no mode 5 -/
theorem nine5 : runOk (lf1 9) 4 0x53a3288 ⟨(-541165879296), (-670014898176), 268435456000, 60129542144, 51539607552, 10737418240⟩ = false := by decide +kernel
/-- a leaf of mode 3 called mode 2 (F /= 0) -/
theorem nine2 : runOk (lf1 9) 4 0x32a3288 ⟨(-541165879296), (-670014898176), 268435456000, 60129542144, 51539607552, 10737418240⟩ = false := by decide +kernel
/-- the other leaf of mode 3 called mode 2 -/
theorem nine2b : runOk (lf1 9) 4 0x23a3288 ⟨(-541165879296), (-670014898176), 268435456000, 60129542144, 51539607552, 10737418240⟩ = false := by decide +kernel
/-- a record of chart 4, relation 3, T < 0: modes 2, 4, 2, 4, 4, 4 -/
theorem good4 : runOk (lfC true true 3) 5 0x44a4824928a ⟨927712935936, 171798691840, 85899345920, 103079215104, 171798691840, 85899345920⟩ = true := by decide +kernel
/-- a leaf of mode 4 called mode 2 -/
theorem four2 : runOk (lfC true true 3) 5 0x44a4822928a ⟨927712935936, 171798691840, 85899345920, 103079215104, 171798691840, 85899345920⟩ = false := by decide +kernel
/-- a leaf of mode 4 called mode 5 -/
theorem four5 : runOk (lfC true true 3) 5 0x44a4825928a ⟨927712935936, 171798691840, 85899345920, 103079215104, 171798691840, 85899345920⟩ = false := by decide +kernel
/-- read in chart 3 -/
theorem fourC : runOk (lfC false true 3) 5 0x44a4824928a ⟨927712935936, 171798691840, 85899345920, 103079215104, 171798691840, 85899345920⟩ = false := by decide +kernel
/-- a box next to a kite with H = 0, relation 1: the sign of K0 -/
theorem goodS1 : runOk (lfS 1 1 12) 2 0x7 ⟨(-398475657216), (-1002606428160), 221207592960, 117440512, 805306368, 83886080⟩ = true := by decide +kernel
/-- there the last signs with H /= 0 fail -/
theorem one5 : runOk (lfS 1 1 12) 2 0x5 ⟨(-398475657216), (-1002606428160), 221207592960, 117440512, 805306368, 83886080⟩ = false := by decide +kernel
/-- the constant with the wrong sign -/
theorem oneS : runOk (lfS 1 (-1) 12) 2 0x7 ⟨(-398475657216), (-1002606428160), 221207592960, 117440512, 805306368, 83886080⟩ = false := by decide +kernel
/-- the same for relation 2 -/
theorem goodS2 : runOk (lfS 2 1 0) 2 0x7 ⟨(-553849454592), (-324135813120), 240207790080, 469762048, 402653184, 41943040⟩ = true := by decide +kernel
/-- there the last signs with H /= 0 fail -/
theorem two5 : runOk (lfS 2 1 0) 2 0x5 ⟨(-553849454592), (-324135813120), 240207790080, 469762048, 402653184, 41943040⟩ = false := by decide +kernel
/-- the constant with the wrong sign -/
theorem twoS : runOk (lfS 2 (-1) 0) 2 0x7 ⟨(-553849454592), (-324135813120), 240207790080, 469762048, 402653184, 41943040⟩ = false := by decide +kernel
/-- the kite x2 = .8514 of relation 7: the fourth case of OO50K -/
theorem goodS7 : runOk (lfS 7 1 12) 2 0x7 ⟨(-396831490048), (-839129235456), 212022067200, 117440512, 1610612736, 41943040⟩ = true := by decide +kernel
/-- there the last signs with H /= 0 fail -/
theorem seven5 : runOk (lfS 7 1 12) 2 0x5 ⟨(-396831490048), (-839129235456), 212022067200, 117440512, 1610612736, 41943040⟩ = false := by decide +kernel
/-- the constant with the wrong sign -/
theorem sevenS : runOk (lfS 7 (-1) 12) 2 0x7 ⟨(-396831490048), (-839129235456), 212022067200, 117440512, 1610612736, 41943040⟩ = false := by decide +kernel
/-- read as relation 8 -/
theorem seven8 : runOk (lfS 8 1 12) 2 0x7 ⟨(-396831490048), (-839129235456), 212022067200, 117440512, 1610612736, 41943040⟩ = false := by decide +kernel
/-- the kite of relation 8: the sign of K0 -/
theorem goodS8 : runOk (lfS 8 1 3) 2 0x7 ⟨(-434529894400), (-308834992128), 239536701440, 469762048, 402653184, 41943040⟩ = true := by decide +kernel
/-- there the last signs with H /= 0 fail -/
theorem eight5 : runOk (lfS 8 1 3) 2 0x5 ⟨(-434529894400), (-308834992128), 239536701440, 469762048, 402653184, 41943040⟩ = false := by decide +kernel
/-- the constant with the wrong sign -/
theorem eightS : runOk (lfS 8 (-1) 3) 2 0x7 ⟨(-434529894400), (-308834992128), 239536701440, 469762048, 402653184, 41943040⟩ = false := by decide +kernel
/-- read as relation 7 -/
theorem eight7 : runOk (lfS 7 1 3) 2 0x7 ⟨(-434529894400), (-308834992128), 239536701440, 469762048, 402653184, 41943040⟩ = false := by decide +kernel

end KSD.Bad2
