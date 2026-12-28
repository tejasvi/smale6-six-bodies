import Mathlib.Data.Nat.Notation
import Mathlib.Util.CompileInductive

set_option autoImplicit false

/-! # PT.Sca (k40Tm4, 2026-12-23): packed Taylor evaluator: the constants of the root letters, made by the kernel. NO PROOF is needed about them: the check of `|lam^2 d - 1| ≤ 3/4` decides.

Numbers: `z` of a register as two numbers with offset `2^39` (units `2^-30`); `lam` with offset 8192 and 8 fraction bits; the third letter `v` with offset `2^24` and 20 fraction bits.
Every value is handed on as an argument (kernel: cached, compiled code: computed once). -/

namespace PT

/-- `if c then t else e` for numbers -/
def iteN (c : Bool) (t e : ℕ) : ℕ := @Bool.rec (fun _ => ℕ) e t c

/-- one Newton step for the square root of `s` -/
def nwt (s m : ℕ) : ℕ := Nat.shiftRight (Nat.add m (Nat.div s m)) (nat_lit 1)
def nwt2 (s m : ℕ) : ℕ := nwt s (nwt s m)
/-- a power of 2 between the square root and its double, for `t` from `2^34` to `2^66` (`Nat.log2` is slow in the kernel) -/
def pw2 (t : ℕ) : ℕ := iteN (Nat.ble t (nat_lit 1125899906842624)) (iteN (Nat.ble t (nat_lit 4398046511104)) (iteN (Nat.ble t (nat_lit 274877906944)) (iteN (Nat.ble t (nat_lit 68719476736)) (nat_lit 262144) (nat_lit 524288)) (iteN (Nat.ble t (nat_lit 1099511627776)) (nat_lit 1048576) (nat_lit 2097152))) (iteN (Nat.ble t (nat_lit 70368744177664)) (iteN (Nat.ble t (nat_lit 17592186044416)) (nat_lit 4194304) (nat_lit 8388608)) (iteN (Nat.ble t (nat_lit 281474976710656)) (nat_lit 16777216) (nat_lit 33554432)))) (iteN (Nat.ble t (nat_lit 288230376151711744)) (iteN (Nat.ble t (nat_lit 18014398509481984)) (iteN (Nat.ble t (nat_lit 4503599627370496)) (nat_lit 67108864) (nat_lit 134217728)) (iteN (Nat.ble t (nat_lit 72057594037927936)) (nat_lit 268435456) (nat_lit 536870912))) (iteN (Nat.ble t (nat_lit 4611686018427387904)) (iteN (Nat.ble t (nat_lit 1152921504606846976)) (nat_lit 1073741824) (nat_lit 2147483648)) (iteN (Nat.ble t (nat_lit 18446744073709551616)) (nat_lit 4294967296) (nat_lit 8589934592))))
/-- square root, three steps from a power of 2: relative error below `4 / 10000` -/
def rt3 (t : ℕ) : ℕ := nwt t (nwt2 t (pw2 t))

/-! ## `z^(-1/2)` -/

def off (z : ℕ) : ℕ := Nat.add (Nat.sub z (nat_lit 549755813888)) (Nat.sub (nat_lit 549755813888) z)
/-- `x 2^8 / m`, rounded -/
def rdv (x m : ℕ) : ℕ := Nat.div (Nat.add (Nat.shiftLeft x (nat_lit 8)) (Nat.shiftRight m (nat_lit 1))) m
def pck (a b : ℕ) : ℕ := Nat.add (Nat.land a (nat_lit 16383)) (Nat.shiftLeft (Nat.land b (nat_lit 16383)) (nat_lit 14))
/-- the sign: `Re (lam conj old) ≥ 0` -/
def mks7 (o1 o2 l1 l2 : ℕ) : ℕ :=
  iteN (Nat.ble (Nat.shiftLeft (Nat.add (Nat.add l1 l2) (Nat.add o1 o2)) (nat_lit 13)) (Nat.add (Nat.add (Nat.mul l1 o1) (Nat.mul l2 o2)) (nat_lit 134217728))) (pck l1 l2) (pck (Nat.sub (nat_lit 16384) l1) (Nat.sub (nat_lit 16384) l2))
def mks6 (old l1 l2 : ℕ) : ℕ := iteN (Nat.beq old (nat_lit 0)) (pck l1 l2) (mks7 (Nat.land old (nat_lit 16383)) (Nat.shiftRight old (nat_lit 14)) l1 l2)
def mks5 (zb old A B : ℕ) : ℕ := mks6 old (Nat.add (nat_lit 8192) A) (iteN (Nat.ble (nat_lit 549755813888) zb) (Nat.sub (nat_lit 8192) B) (Nat.add (nat_lit 8192) B))
def mks4 (za zb old c1 c2 : ℕ) : ℕ := mks5 zb old (iteN (Nat.ble (nat_lit 549755813888) za) c1 c2) (iteN (Nat.ble (nat_lit 549755813888) za) c2 c1)
def mks3 (za zb old nb m r : ℕ) : ℕ := mks4 za zb old (rdv r m) (rdv (Nat.div (Nat.shiftLeft nb (nat_lit 29)) r) m)
def mks2 (za zb old na nb m : ℕ) : ℕ := mks3 za zb old nb m (rt3 (Nat.shiftLeft (Nat.add m na) (nat_lit 29)))
def mks1 (za zb old na nb : ℕ) : ℕ := mks2 za zb old na nb (nwt2 (Nat.add (Nat.mul na na) (Nat.mul nb nb)) (Nat.add na nb))
/-- with old constants: one step of order 3, `lam (15 - h (10 - 3 h)) / 8`, `h = z lam^2`; residues modulo `2^200` -/
def mh4 (L1 L2 : ℕ) : ℕ := pck (Nat.shiftRight (Nat.land (Nat.add L1 (nat_lit 0x1000400000000000000000000000)) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffff)) (nat_lit 95)) (Nat.shiftRight (Nat.land (Nat.add L2 (nat_lit 0x1000400000000000000000000000)) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffff)) (nat_lit 95))
def mh3 (a b w1 w2 : ℕ) : ℕ := mh4 (Nat.sub (Nat.add (Nat.mul a w1) (nat_lit 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (Nat.mul b w2)) (Nat.add (Nat.mul a w2) (Nat.mul b w1))
def mh2 (a b h1 h2 t1 t2 : ℕ) : ℕ := mh3 a b (Nat.sub (nat_lit 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00000000000000000000000) (Nat.sub (Nat.add (Nat.mul h1 t1) (nat_lit 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (Nat.mul h2 t2))) (Nat.sub (nat_lit 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Nat.add (Nat.mul h1 t2) (Nat.mul h2 t1)))
def mh1 (a b h1 h2 : ℕ) : ℕ := mh2 a b h1 h2 (Nat.sub (nat_lit 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002800000000000) (Nat.mul (nat_lit 3) h1)) (Nat.sub (nat_lit 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Nat.mul (nat_lit 3) h2))
def mh0 (z1 z2 a b s1 s2 : ℕ) : ℕ := mh1 a b (Nat.sub (Nat.add (Nat.mul z1 s1) (nat_lit 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (Nat.mul z2 s2)) (Nat.add (Nat.mul z1 s2) (Nat.mul z2 s1))
def mha (z1 z2 a b : ℕ) : ℕ := mh0 z1 z2 a b (Nat.sub (Nat.add (Nat.mul a a) (nat_lit 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (Nat.mul b b)) (Nat.mul (Nat.add a a) b)
def mhb (za zb old : ℕ) : ℕ := mha (Nat.add za (nat_lit 0xffffffffffffffffffffffffffffffffffffffff8000000000)) (Nat.add zb (nat_lit 0xffffffffffffffffffffffffffffffffffffffff8000000000)) (Nat.add (Nat.land old (nat_lit 16383)) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffe000)) (Nat.add (Nat.shiftRight old (nat_lit 14)) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffe000))
/-- **`z^(-1/2)`**: principal root for `old = 0`, else continued from `old`; 14 + 14 bits -/
def mks (za zb old : ℕ) : ℕ := iteN (Nat.beq old (nat_lit 0)) (mks1 za zb old (off za) (off zb)) (mhb za zb old)

/-! ## the third letter: `y^3 = G`, Newton steps `y ← (2 y + G / y^2) / 3` -/

def yst4 (Y1 Y2 X1 X2 D KD : ℕ) : ℕ :=
  Nat.add (Nat.land (Nat.div (Nat.add (Nat.add Y1 Y1) (Nat.div (Nat.land (Nat.add (Nat.shiftLeft X1 (nat_lit 30)) KD) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffff)) D)) (nat_lit 3)) (nat_lit 67108863))
    (Nat.shiftLeft (Nat.land (Nat.div (Nat.add (Nat.add Y2 Y2) (Nat.div (Nat.land (Nat.add (Nat.shiftLeft X2 (nat_lit 30)) KD) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffff)) D)) (nat_lit 3)) (nat_lit 67108863)) (nat_lit 26))
def yst3 (g1 g2 Y1 Y2 s1 s2 D : ℕ) : ℕ :=
  yst4 Y1 Y2 (Nat.add (Nat.mul g1 s1) (Nat.mul g2 s2)) (Nat.sub (Nat.add (Nat.mul g2 s1) (Nat.shiftLeft (nat_lit 1) (nat_lit 640))) (Nat.mul g1 s2)) D (Nat.shiftLeft D (nat_lit 24))
def yst2 (g1 g2 Y1 Y2 a b aa bb : ℕ) : ℕ :=
  yst3 g1 g2 Y1 Y2 (Nat.sub (Nat.add aa (Nat.shiftLeft (nat_lit 1) (nat_lit 420))) bb) (Nat.mul (Nat.add a a) b)
    (Nat.mul (Nat.land (Nat.add aa bb) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.land (Nat.add aa bb) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffff)))
def yst1 (g1 g2 Y1 Y2 a b : ℕ) : ℕ := yst2 g1 g2 Y1 Y2 a b (Nat.mul a a) (Nat.mul b b)
/-- one step; `g1`, `g2` residues modulo `2^200`, `Y` = 26 + 26 bits -/
def yst (g1 g2 Y : ℕ) : ℕ :=
  yst1 g1 g2 (Nat.land Y (nat_lit 67108863)) (Nat.shiftRight Y (nat_lit 26)) (Nat.add (Nat.land Y (nat_lit 67108863)) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffff000000)) (Nat.add (Nat.shiftRight Y (nat_lit 26)) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffff000000))
/-- `n` steps -/
def ystn (g1 g2 : ℕ) (n Y : ℕ) : ℕ := @Nat.rec (fun _ => ℕ) Y (fun _ r => yst g1 g2 r) n
/-- residue modulo `2^200` of a number with offset `2^39` -/
def rs39 (z : ℕ) : ℕ := Nat.add z (nat_lit 0xffffffffffffffffffffffffffffffffffffffff8000000000)
/-- `1024 |G|^(1/3)` up to 13 percent from `n = |G|^2` (units `2^-60`), `|G|` from `2^-12` to 16 -/
def cr3 (n : ℕ) : ℕ := iteN (Nat.ble n (nat_lit 4503599627370496)) (iteN (Nat.ble n (nat_lit 17592186044416)) (iteN (Nat.ble n (nat_lit 1099511627776)) (iteN (Nat.ble n (nat_lit 274877906944)) (nat_lit 72) (nat_lit 91)) (iteN (Nat.ble n (nat_lit 4398046511104)) (nat_lit 114) (nat_lit 144))) (iteN (Nat.ble n (nat_lit 281474976710656)) (iteN (Nat.ble n (nat_lit 70368744177664)) (nat_lit 181) (nat_lit 228)) (iteN (Nat.ble n (nat_lit 1125899906842624)) (nat_lit 287) (nat_lit 362)))) (iteN (Nat.ble n (nat_lit 1152921504606846976)) (iteN (Nat.ble n (nat_lit 72057594037927936)) (iteN (Nat.ble n (nat_lit 18014398509481984)) (nat_lit 456) (nat_lit 575)) (iteN (Nat.ble n (nat_lit 288230376151711744)) (nat_lit 724) (nat_lit 912))) (iteN (Nat.ble n (nat_lit 18446744073709551616)) (iteN (Nat.ble n (nat_lit 4611686018427387904)) (nat_lit 1149) (nat_lit 1448)) (iteN (Nat.ble n (nat_lit 73786976294838206464)) (nat_lit 1825) (nat_lit 2299))))
/-- start: unit vector `e` (offset `2^24`, 26 + 26 bits) times `m / 1024` -/
def yst0 (e m : ℕ) : ℕ :=
  Nat.add (Nat.sub (Nat.shiftRight (Nat.add (Nat.mul (Nat.land e (nat_lit 67108863)) m) (Nat.shiftLeft (Nat.sub (nat_lit 4096) m) (nat_lit 24))) (nat_lit 10)) (nat_lit 50331648))
    (Nat.shiftLeft (Nat.sub (Nat.shiftRight (Nat.add (Nat.mul (Nat.shiftRight e (nat_lit 26)) m) (Nat.shiftLeft (Nat.sub (nat_lit 4096) m) (nat_lit 24))) (nat_lit 10)) (nat_lit 50331648)) (nat_lit 26))
/-- **`y`**: from the old value one step; without an old value four steps from the direction `e` of `L` and the modulus -/
def mky (za zb old e : ℕ) : ℕ :=
  iteN (Nat.beq old (nat_lit 0)) (ystn (rs39 za) (rs39 zb) (nat_lit 4) (yst0 e (cr3 (Nat.add (Nat.mul (off za) (off za)) (Nat.mul (off zb) (off zb)))))) (yst (rs39 za) (rs39 zb) old)

def ylm2 (a b n h : ℕ) : ℕ :=
  Nat.add (Nat.land (Nat.div (Nat.land (Nat.add (Nat.shiftLeft a (nat_lit 28)) h) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffff)) n) (nat_lit 4095))
    (Nat.shiftLeft (Nat.land (Nat.div (Nat.land (Nat.sub (Nat.add (Nat.shiftLeft (nat_lit 1) (nat_lit 400)) h) (Nat.shiftLeft b (nat_lit 28))) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffff)) n) (nat_lit 4095)) (nat_lit 12))
def ylm1 (a b n : ℕ) : ℕ := ylm2 a b n (Nat.add (Nat.shiftLeft n (nat_lit 11)) (Nat.shiftRight n (nat_lit 1)))
def ylm0 (a b : ℕ) : ℕ := ylm1 a b (Nat.land (Nat.add (Nat.mul a a) (Nat.mul b b)) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffff))
/-- **`1 / y`** with offset 2048 and 8 fraction bits, 12 + 12 bits -/
def ylm (Y : ℕ) : ℕ := ylm0 (Nat.add (Nat.land Y (nat_lit 67108863)) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffff000000)) (Nat.add (Nat.shiftRight Y (nat_lit 26)) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffff000000))

end PT
