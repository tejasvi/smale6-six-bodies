-- copy of the library file KSL3/LayPt7M1.lean without its comments: the program reads the statement of the theorem in it
import L323K.LaySSV1
import KSL3.LayLL6V1
import KSL3.LaySSK1
import L323K.LayFactsV1
import L323K.PointV4

set_option autoImplicit false
set_option maxHeartbeats 0

namespace EKL6.L323

open MixHoTM.V0 MixHoTM.Sem PK2 PK2.RG MixTMS EKP1 EKX1 EKX1.PK FarKill1 Q012T1 EKP3B.QuadKill EKP3B.QuadBox EKP3B.QuadBox3b NKTube NKTube.DC10 GBC127A1.TP
open EKP3B.QuadBoxE3 Smale6AllMasses.Class127Dziobek C127Asm

theorem lay_point7M {ρ : Fin 3 → ℝ} {u : Fin 10 → ℂ} (hρ : ∀ t, 0 < ρ t) (hz : Z10 ρ u) (hρ1 : ρ ∈ D1)
    (p b o : ℝ) (y : ℕ → ℂ) (hpd : p = V2.pbo1 ρ 0) (hbd : b = V2.pbo1 ρ 1) (hod : o = V2.pbo1 ρ 2)
    (hyd : y = VE.newE ((V2.pbo1 ρ 1 : ℝ) : ℂ) (xN (ofEV (psi1 ρ u))))
    (hr0 : y 0 * y 1 + 1 - (p : ℂ) ^ 3 * (o : ℂ) ^ 9 * y 9 = 0) (hr1 : y 0 * y 2 + 1 - (p : ℂ) ^ 3 * (o : ℂ) ^ 3 * y 10 = 0)
    (hr2 : (b : ℂ) ^ 6 * y 1 * y 2 + 1 - y 11 = 0) (hr4 : y 7 ^ 3 * y 10 ^ 2 = 1)

    (P1 P0 o0 o1 b1 mhl mhu : ℝ) (hP1 : P1 * o ^ 3 * b ^ 4 ≤ p) (hP0 : p ≤ P0 * o ^ 3 * b ^ 4) (ho0 : o0 ≤ o) (ho1 : o ≤ o1) (hb1 : b ≤ b1)
    (hP1p : 0 < P1) (ho0p : 0 < o0) (hmhl : 0 < mhl)
    (Zl0 Wl0 : ℝ) (hZl0p : 0 < Zl0) (hWl0p : 0 < Wl0)

    (rkal rkau rbu rhl rhu sabl sabu sahl sahu sbhl sbhu kabu kahu kbhl kbhu ep pacl pacu Fbl Fbu Fhu sxu Bwl Bwu : ℝ)
    (h3l : rkal ≤ ‖y 3‖) (h3u : ‖y 3‖ ≤ rkau) (h4u : ‖y 4‖ ≤ rbu) (h5l : rhl ≤ ‖y 5‖) (h5u : ‖y 5‖ ≤ rhu)
    (h6l : sabl ≤ ‖y 6‖) (h6u : ‖y 6‖ ≤ sabu) (h7l : sahl ≤ ‖y 7‖) (h7u : ‖y 7‖ ≤ sahu) (h8l : sbhl ≤ ‖y 8‖) (h8u : ‖y 8‖ ≤ sbhu)
    (h9u : ‖y 9‖ ≤ kabu) (h10u : ‖y 10‖ ≤ kahu) (h11l : kbhl ≤ ‖y 11‖) (h11u : ‖y 11‖ ≤ kbhu)
    (hep : ‖eLay (p : ℂ) (b : ℂ) (o : ℂ) y 0 - 1‖ ≤ ep) (hpl : pacl ≤ ‖eLay (p : ℂ) (b : ℂ) (o : ℂ) y 0‖)
    (hpu : ‖eLay (p : ℂ) (b : ℂ) (o : ℂ) y 0‖ ≤ pacu)
    (hFbl : Fbl ≤ ‖eLay (p : ℂ) (b : ℂ) (o : ℂ) y 1‖) (hFbu : ‖eLay (p : ℂ) (b : ℂ) (o : ℂ) y 1‖ ≤ Fbu)
    (hFhu : ‖eLay (p : ℂ) (b : ℂ) (o : ℂ) y 2‖ ≤ Fhu) (hsx : ‖eLay (p : ℂ) (b : ℂ) (o : ℂ) y 10‖ ≤ sxu)
    (hBwl : Bwl ≤ ‖y 7 - (p : ℂ) ^ 2 * (o : ℂ) ^ 6 * ((b : ℂ) ^ 4 * y 3 + y 5)‖)
    (hBwu : ‖y 7 - (p : ℂ) ^ 2 * (o : ℂ) ^ 6 * ((b : ℂ) ^ 4 * y 3 + y 5)‖ ≤ Bwu)
    (h3lp : 0 < rkal) (h5lp : 0 < rhl) (h6lp : 0 < sabl) (h7lp : 0 < sahl) (h8lp : 0 < sbhl) (h11lp : 0 < kbhl) (hplp : 0 < pacl)
    (hFblp : 0 < Fbl)

    (sc kc rc ks : ℂ) (sr kr rr : ℝ) (hsd : ‖y 7 - sc‖ ≤ sr) (hkd : ‖y 10 - kc‖ ≤ kr) (hrd : ‖y 3 - rc‖ ≤ rr)
    (nscl nscu nkc nrcl nks nirc nksrc eks gks : ℝ) (hnscl : nscl ≤ ‖sc‖) (hnscu : ‖sc‖ ≤ nscu) (hnkc : ‖kc‖ ≤ nkc)
    (hnrcl : nrcl ≤ ‖rc‖) (hnks : ‖ks‖ ≤ nks) (hnirc : ‖rc⁻¹‖ ≤ nirc) (hnksrc : ‖ks * rc⁻¹‖ ≤ nksrc) (heks : ‖sc⁻¹ - ks ^ 2‖ ≤ eks)
    (hsr : sr < nscl) (hrr : rr < nrcl) (hgks : gks ≤ ‖kc * sc + ks‖ - (nkc * sr + nscu * kr + kr * sr)) (hgks0 : 0 < gks)
    (Lc : ℂ) (hLc : Lc = (((mhl + mhu) / 2 : ℝ) : ℂ) * (ks * rc⁻¹)) (ncl ncu : ℝ) (hncl : ncl ≤ ‖Lc‖) (hncu : ‖Lc‖ ≤ ncu)

    (cZ cW cZ4 cW2 c26 c2 c313 c33 c5 c523 c59 c218 c6Z c4Z c2Z cb2Z cbZ cbW c9a c9b c9c c7 : ℝ)
    (mcZ : P0 ^ 2 * o1 ^ 16 * b1 ^ 12 ≤ cZ) (mcW : P0 ^ 2 * o1 ^ 12 * b1 ^ 12 ≤ cW) (mcZ4 : P0 ^ 2 * o1 ^ 16 * b1 ^ 8 ≤ cZ4)
    (mcW2 : P0 ^ 4 * o1 ^ 24 * b1 ^ 20 ≤ cW2) (mc26 : P0 ^ 2 * o1 ^ 12 * b1 ^ 8 ≤ c26) (mc2 : P0 ^ 2 * o1 ^ 6 * b1 ^ 8 ≤ c2)
    (mc313 : P0 ^ 3 * o1 ^ 22 * b1 ^ 12 ≤ c313) (mc33 : P0 ^ 3 * o1 ^ 12 * b1 ^ 12 ≤ c33) (mc5 : P0 ^ 5 * o1 ^ 30 * b1 ^ 26 ≤ c5)
    (mc523 : P0 ^ 5 * o1 ^ 38 * b1 ^ 24 ≤ c523) (mc59 : P0 ^ 5 * o1 ^ 24 * b1 ^ 24 ≤ c59) (mc218 : P0 ^ 2 * o1 ^ 24 * b1 ^ 12 ≤ c218)
    (mc6Z : P0 ^ 2 * o1 ^ 22 * b1 ^ 12 ≤ c6Z) (mc4Z : P0 ^ 2 * o1 ^ 20 * b1 ^ 12 ≤ c4Z) (mc2Z : P0 ^ 2 * o1 ^ 18 * b1 ^ 12 ≤ c2Z)
    (mcb2Z : P0 ^ 2 * o1 ^ 18 * b1 ^ 18 ≤ cb2Z) (mcbZ : P0 ^ 2 * o1 ^ 16 * b1 ^ 18 ≤ cbZ) (mcbW : P0 ^ 2 * o1 ^ 12 * b1 ^ 18 ≤ cbW)
    (mc9a : P0 ^ 9 * o1 ^ 64 * b1 ^ 46 ≤ c9a) (mc9b : P0 ^ 9 * o1 ^ 62 * b1 ^ 46 ≤ c9b) (mc9c : P0 ^ 9 * o1 ^ 58 * b1 ^ 46 ≤ c9c)
    (mc7 : P0 ^ 7 * o1 ^ 42 * b1 ^ 34 ≤ c7)

    (E2u Z2l Z2u EWu Wl Wu Zs D23l D23u : ℝ)
    (cE2 : cZ + cZ4 * rbu / rkal + cZ * sabu / (rkal * Zl0) ≤ E2u) (cZ2l : Z2l ≤ sabl / rkau - E2u) (cZ2u : sabu / rkal + E2u ≤ Z2u)
    (cEW : cW2 * rhu / (rkal * Wl0) ≤ EWu) (cWl : Wl ≤ Bwl / rkau - EWu) (cWu : Bwu / rkal + EWu ≤ Wu) (cWlp : 0 < Wl)
    (cZs : Zs ≤ Z2l - cZ) (cZsp : 0 < Zs) (cD23l : D23l ≤ Z2l - cZ - o1 ^ 4 * Wu) (cD23lp : 0 < D23l) (cD23u : Z2u + cZ + o1 ^ 4 * Wu ≤ D23u)
    (cWs : 0 < Wl - cW)

    (t02u t03u lbu lhu w21u w31u w23au w23bu w23u k3wu nu1 nu2 nuu r31 r32 r3u q4u q5u k5fu p10u p12u p13u p20u p21u : ℝ)
    (ct02 : c313 * kabu ≤ t02u) (ct03 : c33 * kahu ≤ t03u) (clb : P0 * o1 ^ 6 * (kabu * Z2u) ≤ lbu) (clh : P0 * (kahu * (cW + Wu)) ≤ lhu)
    (cw21 : cZ4 * (rbu * Z2u) ≤ w21u * (sabl * Zs)) (cw31 : c26 * (rhu * (cW + Wu)) ≤ w31u * (sahl * Wl))
    (cw23a : c26 * (sbhu * Z2u) ≤ w23au * (sabl * D23l)) (cw23b : c26 * (sbhu * (cW + Wu)) ≤ w23bu * (sahl * D23l))
    (cw23 : c26 * sbhu ≤ w23u * (rkal * D23l)) (ck3w : o1 ^ 6 * sbhu ≤ k3wu * (rkal * pacl * D23l))
    (cnu1 : c523 * (kabu * sabu) ≤ nu1 * (Z2l ^ 2 * rkal)) (cnu2 : c59 * (kahu * sahu) ≤ nu2 * ((Wl - cW) ^ 2 * rkal))
    (cnu : nu1 + nu2 ≤ nuu)
    (cr31 : c218 * (Fbu * rbu) ≤ r31 * (Zs ^ 2 * pacl * rkal)) (cr32 : cW * (Fhu * rhu) ≤ r32 * (Wl ^ 2 * pacl * rkal))
    (cr3 : 3 / 2 * (r31 + r32) ≤ r3u)
    (cq4 : 2 / 3 * (c6Z * (rbu * D23u)) ≤ q4u * (Fbl * Zs ^ 2 * sbhl)) (cq5 : 2 / 3 * cZ ≤ q5u * (mhl * kbhl * D23l))
    (ck5f : c5 * (kabu * rkau * Z2u ^ 2) ≤ k5fu * (sabl * mhl * kbhl * D23l))
    (cp10 : c2 * pacu ≤ p10u) (cp12 : Fbu ≤ p12u * o0 ^ 2) (cp13 : Fhu ≤ p13u * o0 ^ 6) (cp20 : c5 * kabu ≤ p20u)
    (cp21 : b1 ^ 6 * Fbu ≤ p21u)
    (p12k3wu p13k3wu q4p12u q4p13u qa qb q4k5u qc qd q4k5p12u qe qf q4k5p13u : ℝ)
    (cp12k3w : o1 ^ 4 * (Fbu * sbhu) ≤ p12k3wu * (rkal * pacl * D23l)) (cp13k3w : Fhu * sbhu ≤ p13k3wu * (rkal * pacl * D23l))
    (cq4p12 : 2 / 3 * (c4Z * (rbu * D23u)) ≤ q4p12u * (Zs ^ 2 * sbhl))
    (cq4p13 : 2 / 3 * (cZ * (rbu * Fhu * D23u)) ≤ q4p13u * (Zs ^ 2 * sbhl * Fbl))
    (cqa : 2 / 3 * cb2Z ≤ qa * (mhl * kbhl * D23l))
    (cqb : 2 / 3 * (c9a * (kabu * rbu * Z2u ^ 2)) ≤ qb * (sabl * Fbl * mhl * kbhl * D23l * Zs ^ 2)) (cq4k5 : qa + qb ≤ q4k5u)
    (cqc : 2 / 3 * (cbZ * Fbu) ≤ qc * (mhl * kbhl * D23l))
    (cqd : 2 / 3 * (c9b * (kabu * rbu * Z2u ^ 2)) ≤ qd * (sabl * mhl * kbhl * D23l * Zs ^ 2)) (cq4k5p12 : qc + qd ≤ q4k5p12u)
    (cqe : 2 / 3 * (cbW * Fhu) ≤ qe * (kbhl * D23l))
    (cqf : 2 / 3 * (c9c * (kabu * rbu * Fhu * Z2u ^ 2)) ≤ qf * (sabl * Fbl * kbhl * D23l * Zs ^ 2)) (cq4k5p13 : qe + qf ≤ q4k5p13u)

    (wcb epsu K4u zr x1l xu k5su dlow : ℝ)
    (cwcb : o1 ^ 4 * (rbu * Wu) ≤ wcb * (rhl * Zs)) (cK4 : (1 + epsu) * wcb ≤ K4u) (cK41 : K4u < 1)
    (czr : o1 ^ 4 * Wu ≤ zr * D23l) (cx1l : x1l * (kbhu * mhl) ≤ mhl - b1 ^ 6 * o1 ^ 4 * sxu) (cxu : b1 ^ 6 * Fbu ≤ xu * (mhl * kbhl))
    (cx1lp : 0 ≤ x1l - xu * zr) (ck5s : c7 * (kabu * sbhu * Z2u ^ 2) ≤ k5su * (sabl * mhl * kbhl * D23l ^ 2))
    (cdlow : dlow ≤ (1 - K4u) * (x1l - xu * zr) - epsu * xu * (1 + zr) - K4u * k5su) (cdlowp : 0 < dlow)

    (rks ir δ1 twu wq eE Lr Ll Lu mx L1u T2u T3u L1l y0r y2r y3r : ℝ)
    (crks : eks + sr / (nscl * (nscl - sr)) ≤ rks * gks) (cir : rr ≤ ir * (nrcl * (nrcl - rr)))
    (cd1 : nks * ir + nirc * rks + rks * ir ≤ δ1) (ctw : c26 * rhu ≤ twu * (Wl * rkal)) (ctw1 : twu < 1)
    (cwq : twu ≤ wq * (1 - twu)) (ceE : ep + lbu ≤ eE * P1)
    (cLr : (nksrc + δ1) * wq + (mhu - mhl) / 2 * (nksrc + δ1) + (mhl + mhu) / 2 * δ1 + eE ≤ Lr) (cLrn : Lr < ncl)
    (cepsu : (Lu + c2 * pacu) * c2Z ≤ epsu * (Fbl * Zs))
    (cLl : Ll ≤ P1 * (ncl - Lr)) (cLu : P0 * (ncu + Lr) ≤ Lu) (cmx : max (P1 * (Lc.re + Lr)) (P0 * (Lc.re + Lr)) ≤ mx)
    (cL1u : 1 + 2 * mx + Lu ^ 2 ≤ L1u ^ 2) (cL1u0 : 0 ≤ L1u) 
    (lr n1l n2 n3 s1 : ℝ) (clr : P0 * Lr + (P0 - P1) / 2 * ncu ≤ lr)
    (cn1l : n1l ^ 2 ≤ (1 + ((P1 + P0) / 2 * Lc.re)) ^ 2 + ((P1 + P0) / 2 * Lc.im) ^ 2) (cn2 : (2 + 3 * ((P1 + P0) / 2 * Lc.re)) ^ 2 + (3 * ((P1 + P0) / 2 * Lc.im)) ^ 2 ≤ n2 ^ 2) (cn20 : 0 ≤ n2)
    (cn3 : (4 / 3 + 3 / 2 * ((P1 + P0) / 2 * Lc.re)) ^ 2 + (3 / 2 * ((P1 + P0) / 2 * Lc.im)) ^ 2 ≤ n3 ^ 2) (cn30 : 0 ≤ n3)
    (cT2u : n2 + 3 * lr ≤ T2u) (cT2u0 : 0 ≤ T2u)
    (cT3u : n3 + 3 / 2 * lr ≤ T3u) (cT3u0 : 0 ≤ T3u)
    (cs1 : s1 ^ 2 ≤ max 0 (max (1 - (min (Lc.re - Lr) 0) ^ 2 / (ncl - Lr) ^ 2) (1 + 2 * min (P1 * (Lc.re - Lr)) (P0 * (Lc.re - Lr)) + Ll ^ 2)))
    (cL1l : L1l ≤ max (n1l - lr) s1) (cL1lp : 0 < L1l)
    (cy0 : Lu ≤ y0r ^ 2 * L1l) (cy2d : 0 < Z2l / cZ - 1 - Lu) (cy2 : Lu ≤ y2r ^ 2 * (Z2l / cZ - 1 - Lu))
    (cy3d : 0 < Wl / cW - Lu) (cy3 : Lu ≤ y3r ^ 2 * (Wl / cW - Lu)) (cy0r : 0 ≤ y0r) (cy2r : 0 ≤ y2r) (cy3r : 0 ≤ y3r)

    (q01 m1u mue muc : ℝ) (cq01 : c2 ≤ q01) (cm1u : b1 ^ 6 * o1 ^ 6 ≤ m1u) (cmm : (1 + q01) * m1u < 1)
    (cmue : q01 * m1u ≤ mue * (1 - (1 + q01) * m1u)) (cmuc : (1 + q01) * m1u ≤ muc * (1 - (1 + q01) * m1u))

    (k1e k1f k1c k1g k1s k2e k2f k2c k2g k2s k3e k3c k3g k3s k4c k4e k4f j4c j4e j4f k5e k5c gBe gBf gBc sBe sBf sBc dB : ℝ)
    (a1e a1f a1c a2e a2f a2c r3e r3f r3c a3e a3f a3c rA rB ea eb ecn ec muu vE vF vC bE1 bE2 bE3 de dc c0u e0u : ℝ)
    (hk1e : ep / 2 + (t02u + t03u) / 2 * (1 + mue) ≤ k1e) (hk1f : 3 / 2 * (lbu * w21u + lhu * w31u) ≤ k1f)
    (hk1c : (t02u + t03u) / 2 * (1 + muc) ≤ k1c)
    (hk1g : 3 / 2 * (lbu * w23au + lhu * w23bu) ≤ k1g) (hk1s : 3 / 2 * (lbu * w23au) ≤ k1s)
    (hk2e : 3 / 2 * ep + 3 / 2 * nuu * (1 + mue) ≤ k2e) (hk2f : ep / 2 + q01 * m1u + (t02u + t03u) / 2 ≤ k2f)
    (hk2c : 3 / 2 * nuu * (1 + muc) ≤ k2c)
    (hk2g : (1 + q01 * m1u + m1u + (t02u + t03u) / 2) * w23u ≤ k2g) (hk2s : (1 + t02u / 2) * w23u ≤ k2s)
    (hmuu : m1u ≤ muu * (1 - ep)) (hep1 : ep < 1) (hmu1 : muu < 1) (hmA : muu * rA < 1)
    (hk3g : (1 + q01 * m1u + m1u) * k3wu + (p12k3wu + p13k3wu) / 2 ≤ k3g) (hk3s : k3wu + p12k3wu / 2 ≤ k3s)
    (hk3c : r3u * (1 + muc) ≤ k3c) (hk3e : r3u * mue ≤ k3e)
    (hk4c : q4u + (q4p12u + q4p13u) / 2 * (1 + muc) ≤ k4c) (hk4e : q4u * p10u / 2 + (q4p12u + q4p13u) / 2 * mue ≤ k4e)
    (hk4f : 3 / 2 * q4u * p10u ≤ k4f)
    (hj4c : q4k5u + (q4k5p12u + q4k5p13u) / 2 * (1 + muc) ≤ j4c) (hj4e : q4k5u * p10u / 2 + (q4k5p12u + q4k5p13u) / 2 * mue ≤ j4e)
    (hj4f : 3 / 2 * q4k5u * p10u ≤ j4f)
    (hk5e : q5u * ((1 + (p20u + p21u) / 2) * mue + p20u / 2) ≤ k5e)
    (hk5c : q5u * ((1 + (p20u + p21u) / 2) * muc + (p20u + p21u) / 2) ≤ k5c)
    (hgBe : k4e + j4e + k5e ≤ gBe) (hgBf : k4f + j4f + k5fu ≤ gBf) (hgBc : k4c + j4c + k5c ≤ gBc)
    (hsBe : j4e + (1 + K4u) * k5e ≤ sBe) (hsBf : j4f + (1 + K4u) * k5fu ≤ sBf) (hsBc : j4c + (1 + K4u) * k5c ≤ sBc)
    (hdB : dB ≤ (1 - m1u) - q01 * m1u * y0r ^ 3 - y2r ^ 3 - y3r ^ 3) (hdB0 : 0 < dB)
    (hrA : q01 * (1 + ep) * (y0r ^ 3 + m1u + y2r ^ 3 + y3r ^ 3) ≤ rA * dB)
    (hea : q01 * (1 + ep) * (q01 * m1u * y0r ^ 3 + m1u + (y2r ^ 3 + y3r ^ 3) * muc) ≤ ea * dB)
    (hecn : ep + q01 * m1u * y0r ^ 3 + (q01 * m1u + ep) * (y2r ^ 3 + y3r ^ 3) ≤ ecn * dB)
    (hrB : rA * (1 + muu) ≤ rB * (1 - muu * rA)) (heb : ea * (1 + muu) ≤ eb * (1 - muu * rA)) (hec : ecn + muu * rA ≤ ec * (1 - muu * rA))
    (hLl0 : 0 < Ll)
    (ha1e : k1e * dlow + k1g * gBe + k1s * sBe ≤ a1e * dlow) (ha1f : k1f * dlow + k1g * gBf + k1s * sBf ≤ a1f * dlow)
    (ha1c : k1c * dlow + k1g * gBc + k1s * sBc ≤ a1c * dlow)
    (ha2e : k2e * dlow + k2g * gBe + k2s * sBe ≤ a2e * dlow) (ha2f : k2f * dlow + k2g * gBf + k2s * sBf ≤ a2f * dlow)
    (ha2c : k2c * dlow + k2g * gBc + k2s * sBc ≤ a2c * dlow)
    (hr3e : k3e * dlow + k3g * gBe + k3s * sBe ≤ r3e * dlow) (hr3f : 0 * dlow + k3g * gBf + k3s * sBf ≤ r3f * dlow)
    (hr3c : k3c * dlow + k3g * gBc + k3s * sBc ≤ r3c * dlow)
    (ha3e : r3e + muu * a2e ≤ a3e * (1 - muu)) (ha3f : r3f + muu * a2f ≤ a3f * (1 - muu)) (ha3c : r3c + muu * a2c ≤ a3c * (1 - muu))
    (nn1e : 0 ≤ a1e) (nn1f : 0 ≤ a1f) (nn1c : 0 ≤ a1c) (nn2e : 0 ≤ a2e) (nn2f : 0 ≤ a2f) (nn2c : 0 ≤ a2c)
    (nn3e : 0 ≤ r3e) (nn3f : 0 ≤ r3f) (nn3c : 0 ≤ r3c)
    (hvEp : 0 < vE) (hvFp : 0 < vF) (hvCp : 0 < vC)
    (hE1 : a1e * vE + a1f * vF + a1c * vC ≤ bE1) (hE2 : a2e * vE + a2f * vF + a2c * vC ≤ bE2) (hE3 : a3e * vE + a3f * vF + a3c * vC ≤ bE3)
    (hvE : (1 + rB / 3) + bE3 + bE2 / 3 ≤ vE) (hvF : (rB + 1) + bE2 + bE3 ≤ vF)
    (hvC : (3 / 2 * Lu + rB + 3 / 2 * Lu * rB) + bE1 + bE2 + 3 / 2 * Lu * (bE2 + bE3) ≤ vC)
    (hde : bE3 + bE2 / 3 ≤ de) (hdc : bE1 + bE2 + 3 / 2 * Lu * (bE2 + bE3) ≤ dc)
    (hc0 : 3 / 2 * Lu + rB + 3 / 2 * Lu * rB ≤ c0u) (he0 : 1 + rB / 3 ≤ e0u)
    (hmain : c0u * (eb + ec) + dc * (rB + 1 + eb + ec) + e0u * eb + de * (rB + eb) <
      3 / 2 * Ll - rB * T2u - rB ^ 2 * T3u)

    (cmh : mhl ≤ 1 - (b1 ^ 6 * o1 ^ 6 + (b1 ^ 6 * (c2 * o1 ^ 6) + o1 ^ 4)))

    (K n0u Bl Bu Hu Lb Bb Hb rb dsep dl Ub rsb Bvl rhoL eL0 eL1 eL2 c266 cA cB Gvl XLk X3Uk rhk sahk Glk : ℝ)
    (dn0 : ‖ne1 (p : ℂ) (b : ℂ) (o : ℂ) y‖ ≤ n0u) (dB1l : Bl ≤ ‖eO (p : ℂ) (b : ℂ) (o : ℂ) y 1‖)
    (dB1u : ‖eO (p : ℂ) (b : ℂ) (o : ℂ) y 1‖ ≤ Bu) (dH2 : ‖eO (p : ℂ) (b : ℂ) (o : ℂ) y 2‖ ≤ Hu)
    (dL6 : Lb ≤ ‖eO (p : ℂ) (b : ℂ) (o : ℂ) y 6‖) (dB7 : ‖eO (p : ℂ) (b : ℂ) (o : ℂ) y 7‖ ≤ Bb)
    (dH8 : ‖eO (p : ℂ) (b : ℂ) (o : ℂ) y 8‖ ≤ Hb)
    (dsp : dsep ≤ ‖eO (p : ℂ) (b : ℂ) (o : ℂ) y 1 - eO (p : ℂ) (b : ℂ) (o : ℂ) y 2‖)
    (cK1 : 1 < K) (cK2 : K ≤ 2) (cn0 : 0 < n0u) (crbu : 0 < rbu) (cBl : 0 < Bl) (cHu : 0 < Hu)
    (cUb : P0 ^ 3 * (o1 * b1) ^ 12 * n0u ≤ Ub) (cdich : K ^ 2 * Ub * Hu < (K - 1) * Bl ^ 2) (crsb : K * Ub / Bl ≤ rsb)
    (crsb1 : rsb < 1)
    (crb : 0 ≤ rb) (cqbb : Bb * rb + Hb * rb ^ 2 < Lb)
    (cdl0 : 0 ≤ dl) (cdl1 : dl ≤ 1) (cdl2 : dl * (3 * Hu + Bu) ≤ dsep - Ub) (cHB : 0 < 3 * Hu + Bu)

    (cwd : K ^ 2 * (cW * rkau) * (c26 * rhu) < (K - 1) * Bwl ^ 2) (cws1 : K * (c26 * rhu) ≤ Bwl) (cwl1 : K * (cW * rkau) ≤ Bwl)
    (cBvl : Bvl ≤ sabl - cZ * rkau - cZ4 * rbu) (cBvlp : 0 < Bvl) (cvd : K ^ 2 * (cZ * rkau) * (cZ4 * rbu) < (K - 1) * Bvl ^ 2)
    (cZl0 : Zl0 ≤ Bvl / (K * rkau) - cZ) (cWl0 : Wl0 ≤ Bwl / (K * rkau))

    (cL1a : rhoL ≤ Bl / (K * Hu)) (cL1 : Bl / (K * Hu) + 1 ≤ Bwl / (K * (cW * rkau)) * (Bl / (K * Hu) - rhoL))
    (cL2 : K * (c26 * rhu) / Bwl * (rhoL + dl + 1) ≤ dl) (crhoL : 0 ≤ rhoL)
    (cf0 : 0 ≤ eL0) (cf1 : 0 ≤ eL1) (cf2 : 0 ≤ eL2) (mc266 : P0 ^ 2 * o1 ^ 12 * b1 ^ 14 ≤ c266)
    (cw0 : c266 ^ 2 ≤ eL0 ^ 2 * rhoL * mhl ^ 2) (cw1 : (b1 * o1) ^ 12 ≤ eL1 ^ 2 * (Bl / (K * Hu)) * mhl ^ 2)
    (cw2 : o1 ^ 8 ≤ eL2 ^ 2 * rb * mhl ^ 2) (cfs : eL0 + eL1 + eL2 < 1)

    (cLS : rsb * (K * rhu / Bwl) < (1 - rsb) * (Bvl / (K * rkau * cW2) - b1 ^ 6 - K * rhu / Bwl))
    (mcA : P0 ^ 4 * o1 ^ 24 * b1 ^ 26 ≤ cA) (mcB : P0 ^ 4 * o1 ^ 32 * b1 ^ 20 ≤ cB) (cSLm : rsb ≤ mhl)
    (cSL : (1 + rsb) * (cA + K * rbu * cB / Bvl) < Bwl * (mhl - rsb) / (K * rkau))

    (cGvl : Gvl ≤ sabl - cZ4 * (b1 ^ 4 * rkau * (1 + K * cZ4 * rbu / Bvl) + rbu)) (cGvlp : 0 < Gvl)
    (cGlk : Glk ≤ sahk - b1 ^ 2 * (c26 * (b1 ^ 4 * rkau * (1 + K * (c26 * rhu) / Bwl) + rhu))) (cGlkp : 0 < Glk)
    (h5k : ‖y 5‖ ≤ rhk * b ^ 4) (h7k : sahk ≤ b ^ 2 * ‖y 7‖)
    (b0 : ℝ) (hb0 : b0 ≤ b) (hb00 : 0 < b0) (cmhu : 1 - (b0 ^ 6 * o0 ^ 6 + o0 ^ 4) ≤ mhu)
    (cXLk : XLk ≤ 1 - rhk / Glk - o1 ^ 8 * rbu / (Gvl * b0 ^ 6))
    (cX3Uk : 1 + o1 ^ 8 * rbu / (Gvl * b0 ^ 6) + (b1 ^ 6 * o1 ^ 6 * (1 + c2) + o1 ^ 4) * (rhk / Glk) ≤ X3Uk)
    (cSSk : rsb * X3Uk < XLk) :
    EKL1.QA (ρ, u) := by
  intro zp hp
  subst hpd hbd hod hyd
  have hl := lfacts hρ hz hρ1
  dsimp only at hl
  obtain ⟨pp, bp, op, M0, M1, M2, M3, U0, U2, U3, U4, U5, U6, U7, U8, U9⟩ := hl
  obtain ⟨-, -, -, E0, E1, E2, E3, ⟨lc, lB, c0, c1, c2', b0', b1', b2'⟩, -, -, -⟩ := facts1 hρ hz hρ1
  set p : ℝ := V2.pbo1 ρ 0 with hpd
  set b : ℝ := V2.pbo1 ρ 1 with hbd
  set o : ℝ := V2.pbo1 ρ 2 with hod
  set y : ℕ → ℂ := VE.newE ((b : ℝ) : ℂ) (xN (ofEV (psi1 ρ u))) with hyd

  have hP0p : 0 < P0 := by
    have h1 : 0 < P0 * o ^ 3 * b ^ 4 := lt_of_lt_of_le pp hP0
    have h2 : 0 < o ^ 3 * b ^ 4 := by positivity
    have e : P0 = (P0 * o ^ 3 * b ^ 4) / (o ^ 3 * b ^ 4) := by rw [eq_div_iff h2.ne']; ring
    rw [e]; exact div_pos h1 h2
  have mono := fun (a c d : ℕ) => lmono pp.le op.le bp.le hP0p.le hP0 ho1 hb1 a c d
  have ms2 : p ^ 2 ≤ c2 := by have := mono 2 0 0; norm_num at this; linarith only [this, mc2]
  have msZ : p ^ 2 * o ^ 10 * b ^ 4 ≤ cZ := by have := mono 2 10 4; norm_num at this; linarith only [this, mcZ]
  have msW : p ^ 2 * o ^ 6 * b ^ 4 ≤ cW := by have := mono 2 6 4; norm_num at this; linarith only [this, mcW]
  have msZ4 : p ^ 2 * o ^ 10 ≤ cZ4 := by have := mono 2 10 0; norm_num at this; linarith only [this, mcZ4]
  have ms26 : p ^ 2 * o ^ 6 ≤ c26 := by have := mono 2 6 0; norm_num at this; linarith only [this, mc26]
  have msW2 : p ^ 4 * o ^ 12 * b ^ 4 ≤ cW2 := by have := mono 4 12 4; norm_num at this; linarith only [this, mcW2]
  have ms266 : p ^ 2 * o ^ 6 * b ^ 6 ≤ c266 := by have := mono 2 6 6; norm_num at this; linarith only [this, mc266]
  have msA : p ^ 4 * o ^ 12 * b ^ 10 ≤ cA := by have := mono 4 12 10; norm_num at this; linarith only [this, mcA]
  have msB : p ^ 4 * o ^ 20 * b ^ 4 ≤ cB := by have := mono 4 20 4; norm_num at this; linarith only [this, mcB]
  have b10 : 0 ≤ b1 := le_trans bp.le hb1
  have o10 : 0 ≤ o1 := le_trans op.le ho1
  have b6 : b ^ 6 ≤ b1 ^ 6 := pow_le_pow_left₀ bp.le hb1 6
  have o6 : o ^ 6 ≤ o1 ^ 6 := pow_le_pow_left₀ op.le ho1 6
  have o4 : o ^ 4 ≤ o1 ^ 4 := pow_le_pow_left₀ op.le ho1 4

  have hmh : mhl ≤ 1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4)) := by
    have t1 : b ^ 6 * o ^ 6 ≤ b1 ^ 6 * o1 ^ 6 := mul_le_mul b6 o6 (by positivity) (by positivity)
    have t2 : b ^ 6 * (p ^ 2 * o ^ 6) ≤ b1 ^ 6 * (c2 * o1 ^ 6) :=
      mul_le_mul b6 (mul_le_mul ms2 o6 (by positivity) (le_trans (by positivity) ms2)) (by positivity) (by positivity)
    linarith only [t1, t2, o4, cmh]
  have hmhu : 1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4)) ≤ mhu := by
    have u1 : b0 ^ 6 * o0 ^ 6 ≤ b ^ 6 * o ^ 6 :=
      mul_le_mul (pow_le_pow_left₀ hb00.le hb0 6) (pow_le_pow_left₀ ho0p.le ho0 6) (by positivity) (by positivity)
    have u2 : o0 ^ 4 ≤ o ^ 4 := pow_le_pow_left₀ ho0p.le ho0 4
    have u3 : 0 ≤ b ^ 6 * (p ^ 2 * o ^ 6) := by positivity
    linarith only [u1, u2, u3, cmhu]
  have mhp : 0 < 1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4)) := lt_of_lt_of_le hmhl hmh
  have mh1 : 1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4)) ≤ 1 := by
    have : 0 ≤ b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4) := by positivity
    linarith only [this]

  have rkalp : 0 < rkal := h3lp
  have rkau0 : 0 < rkau := lt_of_lt_of_le h3lp (le_trans h3l h3u)
  have rhu0 : 0 < rhu := lt_of_lt_of_le h5lp (le_trans h5l h5u)
  have rbu0 : 0 ≤ rbu := le_trans (norm_nonneg _) h4u
  have cWp : 0 < cW := lt_of_lt_of_le (by positivity) msW
  have c26p : 0 < c26 := lt_of_lt_of_le (by positivity) ms26
  have cZp : 0 < cZ := lt_of_lt_of_le (by positivity) msZ
  have cZ4p : 0 < cZ4 := lt_of_lt_of_le (by positivity) msZ4
  have c2p : 0 ≤ c2 := le_trans (by positivity) ms2
  have K0 : 0 < K := by linarith only [cK1]
  have Bwlp : 0 < Bwl := lt_of_lt_of_le (by positivity) cwl1

  have hp3 : p ^ 3 * o ^ 3 ≤ P0 ^ 3 * (o * b) ^ 12 := by
    have := pow_le_pow_left₀ pp.le hP0 3
    calc p ^ 3 * o ^ 3 ≤ (P0 * o ^ 3 * b ^ 4) ^ 3 * o ^ 3 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = P0 ^ 3 * (o * b) ^ 12 := by ring
  have hob : (o * b) ^ 12 ≤ (o1 * b1) ^ 12 := pow_le_pow_left₀ (by positivity) (mul_le_mul ho1 hb1 bp.le o10) 12
  have n0e : eO (p : ℂ) (b : ℂ) (o : ℂ) y 0 = (p : ℂ) * ne1 (p : ℂ) (b : ℂ) (o : ℂ) y := eO0_eq _ _ _ _ hr0 hr1
  obtain ⟨U, hUd⟩ : ∃ x : ℝ, x = p ^ 3 * o ^ 3 * n0u := ⟨_, rfl⟩
  have hU : ‖lc * PN ρ u 1‖ ≤ U := by
    rw [c0, n0e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < p ^ 2 * o ^ 3), abs_of_pos pp, hUd]
    calc p ^ 2 * o ^ 3 * (p * ‖ne1 (p : ℂ) (b : ℂ) (o : ℂ) y‖) ≤ p ^ 2 * o ^ 3 * (p * n0u) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left dn0 pp.le) (by positivity)
      _ = p ^ 3 * o ^ 3 * n0u := by ring
  have hBm : Bl ≤ ‖lc * BN ρ u 1‖ := by rw [c1]; exact dB1l
  have hBuN : ‖lc * BN ρ u 1‖ ≤ Bu := by rw [c1]; exact dB1u
  have hH : ‖lc * PN ρ u 3‖ ≤ Hu := by rw [c2']; exact dH2
  have hδ : dsep ≤ ‖lc * BN ρ u 1 - lc * PN ρ u 3‖ := by rw [c1, c2']; exact dsp
  have hUb : U ≤ Ub := by
    rw [hUd]
    calc p ^ 3 * o ^ 3 * n0u ≤ P0 ^ 3 * (o * b) ^ 12 * n0u := mul_le_mul_of_nonneg_right hp3 cn0.le
      _ ≤ P0 ^ 3 * (o1 * b1) ^ 12 * n0u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hob (by positivity)) cn0.le
      _ ≤ Ub := cUb
  have Upos : 0 < U := by rw [hUd]; positivity
  have hKU : K ^ 2 * U * Hu < (K - 1) * Bl ^ 2 := by
    have : K ^ 2 * U * Hu ≤ K ^ 2 * Ub * Hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUb (by positivity)) cHu.le
    linarith only [this, cdich]
  obtain ⟨rs, hrsd⟩ : ∃ x : ℝ, x = K * U / Bl := ⟨_, rfl⟩
  obtain ⟨rl, hrld⟩ : ∃ x : ℝ, x = Bl / (K * Hu) := ⟨_, rfl⟩
  have hs : Hu * rs ^ 2 - Bl * rs + U < 0 := by
    rw [hrsd]
    have e : Hu * (K * U / Bl) ^ 2 - Bl * (K * U / Bl) + U = U * (Hu * K ^ 2 * U / Bl ^ 2 - (K - 1)) := by field_simp <;> ring
    rw [e]; apply mul_neg_of_pos_of_neg Upos
    rw [sub_neg, div_lt_iff₀ (by positivity)]; linarith only [hKU]
  have hl : Hu * rl ^ 2 - Bl * rl + U < 0 := by
    rw [hrld]
    have e : Hu * (Bl / (K * Hu)) ^ 2 - Bl * (Bl / (K * Hu)) + U = U - (K - 1) * Bl ^ 2 / (K ^ 2 * Hu) := by field_simp <;> ring
    rw [e, sub_neg, lt_div_iff₀ (by positivity)]; linarith only [hKU]
  have hrs0 : 0 ≤ rs := by rw [hrsd]; positivity
  have hsl : rs ≤ rl := by
    rw [hrsd, hrld, div_le_div_iff₀ cBl (by positivity)]
    have h1 : (K - 1) * Bl ^ 2 ≤ 1 * Bl ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [cK2]) (sq_nonneg _)
    linarith only [hKU, h1]
  have hrsb' : rs ≤ rsb := by
    rw [hrsd]; exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hUb K0.le) cBl.le) crsb
  have hrs1 : rs < 1 := lt_of_le_of_lt hrsb' crsb1
  have hdl2r : dl * (3 * Hu + Bu) ≤ dsep - U := by linarith only [cdl2, hUb]

  have hLb : Lb ≤ ‖lB * PN ρ u 2‖ := by rw [b0']; exact dL6
  have hBb : ‖lB * BN ρ u 2‖ ≤ Bb := by rw [b1']; exact dB7
  have hHb : ‖lB * PN ρ u 3‖ ≤ Hb := by rw [b2']; exact dH8

  obtain ⟨lw, hlwd⟩ : ∃ z : ℂ, z = ((p ^ 2 * o ^ 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have A4 : lw * u 4 = ((p ^ 2 * o ^ 6 * b ^ 4 : ℝ) : ℂ) * y 3 := by rw [U4, hlwd]; push_cast; ring
  have A8 : lw * u 8 = ((p ^ 2 * o ^ 6 : ℝ) : ℂ) * y 5 := by rw [U8, hlwd]; push_cast; ring
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast pp.ne'
  have hoc : (o : ℂ) ≠ 0 := by exact_mod_cast op.ne'
  have A6 : lw * (u 4 - u 6 + u 8) = -(y 7 - (p : ℂ) ^ 2 * (o : ℂ) ^ 6 * ((b : ℂ) ^ 4 * y 3 + y 5)) := by
    rw [hlwd, U4, U6, U8]; push_cast; field_simp <;> ring
  obtain ⟨Aw, hAwd⟩ : ∃ x : ℝ, x = p ^ 2 * o ^ 6 * b ^ 4 * rkau := ⟨_, rfl⟩
  obtain ⟨Cw, hCwd⟩ : ∃ x : ℝ, x = p ^ 2 * o ^ 6 * rhu := ⟨_, rfl⟩
  have hAw : ‖lw * u 4‖ ≤ Aw := by rw [A4, lnreal (by positivity), hAwd]; exact mul_le_mul_of_nonneg_left h3u (by positivity)
  have hCw : ‖lw * u 8‖ ≤ Cw := by rw [A8, lnreal (by positivity), hCwd]; exact mul_le_mul_of_nonneg_left h5u (by positivity)
  have hBw : Bwl ≤ ‖lw * (u 4 - u 6 + u 8)‖ := by rw [A6, norm_neg]; exact hBwl
  have Aw0 : 0 < Aw := by rw [hAwd]; positivity
  have Cw0 : 0 < Cw := by rw [hCwd]; positivity
  have AwB : Aw ≤ cW * rkau := by rw [hAwd]; exact mul_le_mul_of_nonneg_right msW rkau0.le
  have CwB : Cw ≤ c26 * rhu := by rw [hCwd]; exact mul_le_mul_of_nonneg_right ms26 rhu0.le
  have wdp : K ^ 2 * Aw * Cw < (K - 1) * Bwl ^ 2 := by
    have h1 : Aw * Cw ≤ (cW * rkau) * (c26 * rhu) := mul_le_mul AwB CwB Cw0.le (le_trans Aw0.le AwB)
    have h2 : K ^ 2 * (Aw * Cw) ≤ K ^ 2 * ((cW * rkau) * (c26 * rhu)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith only [h2, cwd]
  obtain ⟨ws, hwsd⟩ : ∃ x : ℝ, x = K * Cw / Bwl := ⟨_, rfl⟩
  obtain ⟨wl, hwld⟩ : ∃ x : ℝ, x = Bwl / (K * Aw) := ⟨_, rfl⟩
  have hws : Aw * ws ^ 2 - Bwl * ws + Cw < 0 := by
    rw [hwsd]
    have e : Aw * (K * Cw / Bwl) ^ 2 - Bwl * (K * Cw / Bwl) + Cw = Cw * (Aw * K ^ 2 * Cw / Bwl ^ 2 - (K - 1)) := by field_simp <;> ring
    rw [e]; apply mul_neg_of_pos_of_neg Cw0
    rw [sub_neg, div_lt_iff₀ (by positivity)]; linarith only [wdp]
  have hwl : Aw * wl ^ 2 - Bwl * wl + Cw < 0 := by
    rw [hwld]
    have e : Aw * (Bwl / (K * Aw)) ^ 2 - Bwl * (Bwl / (K * Aw)) + Cw = Cw - (K - 1) * Bwl ^ 2 / (K ^ 2 * Aw) := by field_simp <;> ring
    rw [e, sub_neg, lt_div_iff₀ (by positivity)]; linarith only [wdp]
  have hwsl : ws ≤ wl := by
    rw [hwsd, hwld, div_le_div_iff₀ Bwlp (by positivity)]
    have h1 : (K - 1) * Bwl ^ 2 ≤ 1 * Bwl ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [cK2]) (sq_nonneg _)
    linarith only [wdp, h1]
  have hws0 : 0 < ws := by rw [hwsd]; positivity
  have hws1 : ws ≤ 1 := by
    rw [hwsd, div_le_one Bwlp]; linarith only [mul_le_mul_of_nonneg_left CwB K0.le, cws1]
  have hwl1 : 1 ≤ wl := by
    rw [hwld, one_le_div (by positivity)]; linarith only [mul_le_mul_of_nonneg_left AwB K0.le, cwl1]
  have hwsb : ws ≤ K * (c26 * rhu) / Bwl := by
    rw [hwsd]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left CwB K0.le) Bwlp.le
  have hwlb : Bwl / (K * (cW * rkau)) ≤ wl := by
    rw [hwld]; exact div_le_div_of_nonneg_left Bwlp.le (by positivity) (mul_le_mul_of_nonneg_left AwB K0.le)

  obtain ⟨lv, hlvd⟩ : ∃ z : ℂ, z = ((p ^ 2 * o ^ 6 : ℝ) : ℂ) := ⟨_, rfl⟩
  have V4 : lv * u 4 = ((p ^ 2 * o ^ 10 * b ^ 4 : ℝ) : ℂ) * y 3 := by rw [U4, hlvd]; push_cast; ring
  have V7 : lv * u 7 = ((p ^ 2 * o ^ 10 : ℝ) : ℂ) * y 4 := by rw [U7, hlvd]; push_cast; ring
  have V5 : lv * (u 4 - u 5 + u 7) = ((p ^ 2 * o ^ 10 * b ^ 4 : ℝ) : ℂ) * y 3 - y 6 + ((p ^ 2 * o ^ 10 : ℝ) : ℂ) * y 4 := by
    rw [hlvd, U4, U5, U7]; push_cast; field_simp <;> ring
  obtain ⟨Av, hAvd⟩ : ∃ x : ℝ, x = p ^ 2 * o ^ 10 * b ^ 4 * rkau := ⟨_, rfl⟩
  obtain ⟨Cv, hCvd⟩ : ∃ x : ℝ, x = p ^ 2 * o ^ 10 * rbu := ⟨_, rfl⟩
  have hAv : ‖lv * u 4‖ ≤ Av := by rw [V4, lnreal (by positivity), hAvd]; exact mul_le_mul_of_nonneg_left h3u (by positivity)
  have hCv : ‖lv * u 7‖ ≤ Cv := by rw [V7, lnreal (by positivity), hCvd]; exact mul_le_mul_of_nonneg_left h4u (by positivity)
  have hBv : Bvl ≤ ‖lv * (u 4 - u 5 + u 7)‖ := by
    rw [V5]
    have a := norm_sub_norm_le (y 6) (((p ^ 2 * o ^ 10 * b ^ 4 : ℝ) : ℂ) * y 3 + ((p ^ 2 * o ^ 10 : ℝ) : ℂ) * y 4)
    have b' := norm_add_le (((p ^ 2 * o ^ 10 * b ^ 4 : ℝ) : ℂ) * y 3) (((p ^ 2 * o ^ 10 : ℝ) : ℂ) * y 4)
    rw [lnreal (by positivity), lnreal (by positivity)] at b'
    have c := mul_le_mul msZ h3u (norm_nonneg _) cZp.le
    have d := mul_le_mul msZ4 h4u (norm_nonneg _) cZ4p.le
    have e : ‖((p ^ 2 * o ^ 10 * b ^ 4 : ℝ) : ℂ) * y 3 - y 6 + ((p ^ 2 * o ^ 10 : ℝ) : ℂ) * y 4‖ =
        ‖y 6 - (((p ^ 2 * o ^ 10 * b ^ 4 : ℝ) : ℂ) * y 3 + ((p ^ 2 * o ^ 10 : ℝ) : ℂ) * y 4)‖ := by
      rw [← norm_neg]; congr 1; ring
    rw [e]
    linarith only [a, b', c, d, h6l, cBvl]
  have Av0 : 0 < Av := by rw [hAvd]; positivity
  have AvB : Av ≤ cZ * rkau := by rw [hAvd]; exact mul_le_mul_of_nonneg_right msZ rkau0.le
  have CvB : Cv ≤ cZ4 * rbu := by rw [hCvd]; exact mul_le_mul_of_nonneg_right msZ4 rbu0
  have rbup : 0 < rbu := crbu
  have Cv0 : 0 < Cv := by rw [hCvd]; positivity
  have vdp : K ^ 2 * Av * Cv < (K - 1) * Bvl ^ 2 := by
    have h1 : Av * Cv ≤ (cZ * rkau) * (cZ4 * rbu) := mul_le_mul AvB CvB Cv0.le (le_trans Av0.le AvB)
    have h2 : K ^ 2 * (Av * Cv) ≤ K ^ 2 * ((cZ * rkau) * (cZ4 * rbu)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith only [h2, cvd]
  obtain ⟨vs, hvsd⟩ : ∃ x : ℝ, x = K * Cv / Bvl := ⟨_, rfl⟩
  obtain ⟨vl, hvld⟩ : ∃ x : ℝ, x = Bvl / (K * Av) := ⟨_, rfl⟩
  have hvs : Av * vs ^ 2 - Bvl * vs + Cv < 0 := by
    rw [hvsd]
    have e : Av * (K * Cv / Bvl) ^ 2 - Bvl * (K * Cv / Bvl) + Cv = Cv * (Av * K ^ 2 * Cv / Bvl ^ 2 - (K - 1)) := by field_simp <;> ring
    rw [e]; apply mul_neg_of_pos_of_neg Cv0
    rw [sub_neg, div_lt_iff₀ (by positivity)]; linarith only [vdp]
  have hvl : Av * vl ^ 2 - Bvl * vl + Cv < 0 := by
    rw [hvld]
    have e : Av * (Bvl / (K * Av)) ^ 2 - Bvl * (Bvl / (K * Av)) + Cv = Cv - (K - 1) * Bvl ^ 2 / (K ^ 2 * Av) := by field_simp <;> ring
    rw [e, sub_neg, lt_div_iff₀ (by positivity)]; linarith only [vdp]
  have hvsl : vs ≤ vl := by
    rw [hvsd, hvld, div_le_div_iff₀ cBvlp (by positivity)]
    have h1 : (K - 1) * Bvl ^ 2 ≤ 1 * Bvl ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [cK2]) (sq_nonneg _)
    linarith only [vdp, h1]
  have hvsb : vs ≤ K * cZ4 * rbu / Bvl := by
    rw [hvsd]
    apply div_le_div_of_nonneg_right _ cBvlp.le
    have := mul_le_mul_of_nonneg_left CvB K0.le; linarith only [this]

  obtain ⟨k1r, k2r, k3r⟩ := ldict_rho ρ
  have q0 : ρ 0 * p ^ 2 = 1 := by
    have h : b ^ 6 * o ^ 6 = b ^ 6 * (p ^ 2 * o ^ 6) * ρ 0 := by rw [← M1, ← M0, k1r]
    have hb6 : 0 < b ^ 6 * o ^ 6 := by positivity
    have h' : b ^ 6 * o ^ 6 * (ρ 0 * p ^ 2) = b ^ 6 * o ^ 6 * 1 := by linarith only [h]
    exact mul_left_cancel₀ hb6.ne' h'
  have q1 : ρ 1 * (b ^ 6 * p ^ 2 * o ^ 2) = 1 := by
    have h : o ^ 4 = b ^ 6 * (p ^ 2 * o ^ 6) * ρ 1 := by rw [← M2, ← M0, k2r]
    have ho4 : 0 < o ^ 4 := by positivity
    have h' : o ^ 4 * (ρ 1 * (b ^ 6 * p ^ 2 * o ^ 2)) = o ^ 4 * 1 := by linarith only [h]
    exact mul_left_cancel₀ ho4.ne' h'
  have q2' : ρ 2 * (b ^ 6 * p ^ 2 * o ^ 6) = 1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4)) := by
    have h : 1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4)) = b ^ 6 * (p ^ 2 * o ^ 6) * ρ 2 := by rw [← M3, ← M0, k3r]
    linarith only [h]
  have hr0' : ρ 0 = 1 / p ^ 2 := by rw [eq_div_iff (by positivity)]; exact q0
  have hr1' : ρ 1 = 1 / (b ^ 6 * p ^ 2 * o ^ 2) := by rw [eq_div_iff (by positivity)]; exact q1
  have hr2' : ρ 2 = (1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) / (b ^ 6 * p ^ 2 * o ^ 6) := by
    rw [eq_div_iff (by positivity)]; exact q2'

  have hLS : rs * ((1 + ρ 0 + ρ 1 + ρ 2) * ws) < (1 - rs) * (ρ 1 * vl - 1 - ρ 2 * ws) := by
    have e1 : (1 + ρ 0 + ρ 1 + ρ 2) * ws = K * rhu / (b ^ 6 * Bwl) := by
      rw [hr0', hr1', hr2', hwsd, hCwd]; field_simp <;> ring
    have e2 : ρ 1 * vl = Bvl / (K * rkau * (b ^ 10 * p ^ 4 * o ^ 12)) := by rw [hr1', hvld, hAvd]; field_simp <;> ring
    have e3 : ρ 2 * ws = K * (1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) * rhu / (b ^ 6 * Bwl) := by
      rw [hr2', hwsd, hCwd]; field_simp <;> ring
    have key : rs * (K * rhu / Bwl) < (1 - rs) * (Bvl / (K * rkau * (b ^ 4 * p ^ 4 * o ^ 12)) - b ^ 6 -
        K * (1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) * rhu / Bwl) := by
      have l1 : rs * (K * rhu / Bwl) ≤ rsb * (K * rhu / Bwl) := mul_le_mul_of_nonneg_right hrsb' (by positivity)
      have m4 : b ^ 4 * p ^ 4 * o ^ 12 ≤ cW2 := by linarith only [msW2]
      have l2 : Bvl / (K * rkau * cW2) ≤ Bvl / (K * rkau * (b ^ 4 * p ^ 4 * o ^ 12)) :=
        div_le_div_of_nonneg_left cBvlp.le (by positivity) (mul_le_mul_of_nonneg_left m4 (by positivity))
      have l3 : K * (1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) * rhu / Bwl ≤ K * rhu / Bwl := by
        apply div_le_div_of_nonneg_right _ Bwlp.le
        have := mul_le_mul_of_nonneg_left mh1 K0.le
        have := mul_le_mul_of_nonneg_right this rhu0.le
        linarith only [this]
      have hbox : 0 < Bvl / (K * rkau * cW2) - b1 ^ 6 - K * rhu / Bwl := by
        have t : 0 ≤ rsb * (K * rhu / Bwl) := mul_nonneg (le_trans hrs0 hrsb') (by positivity)
        by_contra hneg; push_neg at hneg
        have := mul_nonpos_of_nonneg_of_nonpos (by linarith only [crsb1] : (0 : ℝ) ≤ 1 - rsb) hneg
        linarith only [t, this, cLS]
      have l4 : (1 - rsb) * (Bvl / (K * rkau * cW2) - b1 ^ 6 - K * rhu / Bwl) ≤
          (1 - rs) * (Bvl / (K * rkau * (b ^ 4 * p ^ 4 * o ^ 12)) - b ^ 6 -
            K * (1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) * rhu / Bwl) := by
        apply mul_le_mul (by linarith only [hrsb']) (by linarith only [l2, l3, b6]) hbox.le (by linarith only [hrs1])
      linarith only [l1, l4, cLS]
    rw [e1, e2, e3]
    have t1 : rs * (K * rhu / (b ^ 6 * Bwl)) = rs * (K * rhu / Bwl) / b ^ 6 := by field_simp
    have t2 : (1 - rs) * (Bvl / (K * rkau * (b ^ 10 * p ^ 4 * o ^ 12)) - 1 -
        K * (1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) * rhu / (b ^ 6 * Bwl)) =
        (1 - rs) * (Bvl / (K * rkau * (b ^ 4 * p ^ 4 * o ^ 12)) - b ^ 6 -
          K * (1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) * rhu / Bwl) / b ^ 6 := by
      field_simp <;> ring
    rw [t1, t2]
    exact div_lt_div_of_pos_right key (by positivity)

  have e4 : ρ 2 - rs * (1 + ρ 0 + ρ 1) =
      ((1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) - rs * (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) /
        (b ^ 6 * p ^ 2 * o ^ 6) := by
    rw [hr0', hr1', hr2']; field_simp <;> ring
  have Nlo : mhl - rsb ≤ (1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) -
      rs * (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4)) := by
    have t0 : 0 ≤ b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4) := by positivity
    have t1 : rs * (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4)) ≤ rs * 1 := mul_le_mul_of_nonneg_left (by linarith only [mhp]) hrs0
    linarith only [t1, hmh, hrsb']
  have hSLc : 0 ≤ ρ 2 - rs * (1 + ρ 0 + ρ 1) := by
    rw [e4]; apply div_nonneg _ (by positivity); linarith only [Nlo, cSLm]
  have hSL : (1 + rs) * (1 + ρ 1 * vs) < wl * (ρ 2 - rs * (1 + ρ 0 + ρ 1)) := by
    have e5 : ρ 1 * vs = K * o ^ 8 * rbu / (b ^ 6 * Bvl) := by rw [hr1', hvsd, hCvd]; field_simp <;> ring
    have e6 : wl * (ρ 2 - rs * (1 + ρ 0 + ρ 1)) = Bwl * ((1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) -
        rs * (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) / (K * rkau * (b ^ 10 * p ^ 4 * o ^ 12)) := by
      rw [e4, hwld, hAwd]; field_simp <;> ring
    have key2 : (1 + rs) * (b ^ 10 * p ^ 4 * o ^ 12 + K * rbu * (p ^ 4 * o ^ 20 * b ^ 4) / Bvl) <
        Bwl * ((1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) -
          rs * (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) / (K * rkau) := by
      have mA : b ^ 10 * p ^ 4 * o ^ 12 ≤ cA := by linarith only [msA]
      have l1 : K * rbu * (p ^ 4 * o ^ 20 * b ^ 4) / Bvl ≤ K * rbu * cB / Bvl :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left msB (by positivity)) cBvlp.le
      have l2 : (1 + rs) * (b ^ 10 * p ^ 4 * o ^ 12 + K * rbu * (p ^ 4 * o ^ 20 * b ^ 4) / Bvl) ≤
          (1 + rsb) * (cA + K * rbu * cB / Bvl) :=
        mul_le_mul (by linarith only [hrsb']) (by linarith only [mA, l1]) (by positivity) (by linarith only [hrsb', hrs0])
      have l3 : Bwl * (mhl - rsb) / (K * rkau) ≤ Bwl * ((1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) -
          rs * (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) / (K * rkau) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Nlo Bwlp.le) (by positivity)
      linarith only [l2, l3, cSL]
    rw [e5, e6]
    have t3 : (1 + rs) * (1 + K * o ^ 8 * rbu / (b ^ 6 * Bvl)) =
        (1 + rs) * (b ^ 10 * p ^ 4 * o ^ 12 + K * rbu * (p ^ 4 * o ^ 20 * b ^ 4) / Bvl) / (b ^ 10 * p ^ 4 * o ^ 12) := by
      field_simp <;> ring
    have t4 : Bwl * ((1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) -
        rs * (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) / (K * rkau * (b ^ 10 * p ^ 4 * o ^ 12)) =
        Bwl * ((1 - (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) -
          rs * (b ^ 6 * o ^ 6 + (b ^ 6 * (p ^ 2 * o ^ 6) + o ^ 4))) / (K * rkau) / (b ^ 10 * p ^ 4 * o ^ 12) := by
      field_simp
    rw [t3, t4]
    exact div_lt_div_of_pos_right key2 (by positivity)

  rw [← hrld] at cL1a cL1 cw1
  have hL1 : rhoL * wl ≤ rl * wl - rl - 1 := by
    have : Bwl / (K * (cW * rkau)) * (rl - rhoL) ≤ wl * (rl - rhoL) := mul_le_mul_of_nonneg_right hwlb (by linarith only [cL1a])
    linarith only [this, cL1]
  have hL2 : rhoL * ws ≤ dl * (1 - ws) - ws := by
    have : ws * (rhoL + dl + 1) ≤ K * (c26 * rhu) / Bwl * (rhoL + dl + 1) :=
      mul_le_mul_of_nonneg_right hwsb (by linarith only [crhoL, cdl0])
    linarith only [this, cL2]
  set h : ℝ := mt3 ρ with hhd
  have W0 : wr ρ 0 = p ^ 2 * (b * o) ^ 6 / h := by
    have : wr ρ 0 = mt0 ρ / mt3 ρ := by
      show 1 / ρ 2 = _; unfold mt0 mt3; have := (hρ 2).ne'; have hSs := (Ssum_pos hρ).ne'; field_simp <;> (try rw [div_self hSs])
    rw [this, E1]; ring
  have W1 : wr ρ 1 = (b * o) ^ 6 / h := by
    have : wr ρ 1 = mt1 ρ / mt3 ρ := by
      show ρ 0 / ρ 2 = _; unfold mt1 mt3; have := (hρ 2).ne'; have hSs := (Ssum_pos hρ).ne'; field_simp <;> (try rw [div_self hSs])
    rw [this, E0]; ring
  have W2 : wr ρ 2 = o ^ 4 / h := by
    have : wr ρ 2 = mt2 ρ / mt3 ρ := by
      show ρ 1 / ρ 2 = _; unfold mt2 mt3; have := (hρ 2).ne'; have hSs := (Ssum_pos hρ).ne'; field_simp <;> (try rw [div_self hSs])
    rw [this, E2]
  have hhL : mhl ≤ h := by rw [E3]; exact hmh
  have hh2 : 0 < h ^ 2 := by have := lt_of_lt_of_le hmhl hhL; positivity
  have hhL2 : mhl ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hmhl.le hhL 2
  have hL20 : 0 < mhl ^ 2 := by positivity
  have shareOf : ∀ (a A E : ℝ), a ≤ A → A ≤ E * mhl ^ 2 → 0 ≤ a → a / h ^ 2 ≤ E := by
    intro a A E h1 h2 h3
    have E0' : 0 ≤ E := by
      by_contra hE; push_neg at hE
      have : E * mhl ^ 2 < 0 := mul_neg_of_neg_of_pos hE hL20
      linarith only [this, h1, h2, h3]
    rw [div_le_iff₀ hh2]
    have := mul_le_mul_of_nonneg_left hhL2 E0'
    linarith only [this, h1, h2]
  have wL0 : wr ρ 0 ^ 2 ≤ eL0 ^ 2 * rhoL := by
    have e : wr ρ 0 ^ 2 = (p ^ 2 * o ^ 6 * b ^ 6) ^ 2 / h ^ 2 := by rw [W0, div_pow]; ring
    rw [e]
    exact shareOf _ _ _ (pow_le_pow_left₀ (by positivity) ms266 2) (by linarith only [cw0]) (by positivity)
  have wL1 : wr ρ 1 ^ 2 ≤ eL1 ^ 2 * rl := by
    have e : wr ρ 1 ^ 2 = (o * b) ^ 12 / h ^ 2 := by rw [W1, div_pow]; ring
    have bo12 : (o * b) ^ 12 ≤ (b1 * o1) ^ 12 := by rw [show b1 * o1 = o1 * b1 by ring]; exact hob
    rw [e]
    exact shareOf _ _ _ bo12 (by linarith only [cw1]) (by positivity)
  have wL2 : wr ρ 2 ^ 2 ≤ eL2 ^ 2 * rb := by
    have e : wr ρ 2 ^ 2 = o ^ 8 / h ^ 2 := by rw [W2, div_pow]; ring
    rw [e]
    exact shareOf _ _ _ (pow_le_pow_left₀ op.le ho1 8) (by linarith only [cw2]) (by positivity)

  have rhk0 : 0 ≤ rhk := by
    by_contra hn
    push_neg at hn
    have := mul_neg_of_neg_of_pos hn (by positivity : (0 : ℝ) < b ^ 4)
    linarith only [this, h5k, norm_nonneg (y 5)]
  have X3U0 : 0 ≤ X3Uk := le_trans (by positivity) cX3Uk
  have cSS' : rs * X3Uk < XLk := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hrsb' X3U0) cSSk
  have hSS : ‖zp 2 - 1‖ ≤ vs → ‖zp 3 - 1‖ ≤ ws →
      rs * ‖1 - (ρ 1 : ℂ) * (zp 2 - 1) + (1 + (ρ 0 : ℂ) + (ρ 1 : ℂ)) * (zp 3 - 1)‖ < ‖1 - (ρ 1 : ℂ) * (zp 2 - 1) - (ρ 2 : ℂ) * (zp 3 - 1)‖ :=
    fun hv hw => lay_ssK zp hp p b o y pp bp op M0 M1 M2 M3 U4 U5 U6 U7 U8 o1 b1 mhl c2 cZ4 c26 ho1 hb1 hmh ms2 msZ4 ms26
      rkau rbu rhl rhu sabl sahl sahu (K * cZ4 * rbu / Bvl) (K * (c26 * rhu) / Bwl) rs Gvl XLk X3Uk rhk sahk Glk h3u h4u h5l h5u h6l h5k h7k
      hrs0 hmhl h5lp cGvl cGvlp cGlk cGlkp b0 hb0 hb00 cXLk cX3Uk cSS' (le_trans hv hvsb) (le_trans hw hwsb)

  have hLL : vl ≤ ‖zp 2 - 1‖ → wl ≤ ‖zp 3 - 1‖ → EKL1.HQall ρ u zp := by
    intro hvl' hwl'
    have hZl0' : Zl0 ≤ ‖((p ^ 2 * o ^ 10 * b ^ 4 : ℝ) : ℂ) * zp 2‖ := by
      rw [lnreal (by positivity)]
      have a : ‖zp 2 - 1‖ - 1 ≤ ‖zp 2‖ := by have := norm_sub_le (zp 2) 1; rw [norm_one] at this; linarith only [this]
      have e : p ^ 2 * o ^ 10 * b ^ 4 * vl = Bvl / (K * rkau) := by rw [hvld, hAvd]; field_simp
      have c : p ^ 2 * o ^ 10 * b ^ 4 * (vl - 1) ≤ p ^ 2 * o ^ 10 * b ^ 4 * ‖zp 2‖ :=
        mul_le_mul_of_nonneg_left (by linarith only [a, hvl']) (by positivity)
      linarith only [c, e, msZ, cZl0]
    have hWl0' : Wl0 ≤ ‖((p ^ 2 * o ^ 6 * b ^ 4 : ℝ) : ℂ) * (zp 3 - 1)‖ := by
      rw [lnreal (by positivity)]
      have e : p ^ 2 * o ^ 6 * b ^ 4 * wl = Bwl / (K * rkau) := by rw [hwld, hAwd]; field_simp
      have c : p ^ 2 * o ^ 6 * b ^ 4 * wl ≤ p ^ 2 * o ^ 6 * b ^ 4 * ‖zp 3 - 1‖ := mul_le_mul_of_nonneg_left hwl' (by positivity)
      linarith only [c, e, cWl0]
    exact lay_LL6
      hρ hz zp hp p b o y pp bp op M0 M1 M2 M3 U0 U2 U3 U4 U5 U6 U7 U8 U9 hr0 hr1 hr2 hr4 P1 P0 o0 o1 b1 mhl mhu hP1 hP0 ho0 ho1 hb1 hP1p ho0p hmhl hmh hmhu Zl0 Wl0 
      hZl0p hWl0p hZl0' hWl0' rkal rkau rbu rhl rhu sabl sabu sahl sahu sbhl sbhu kabu kahu kbhl kbhu ep pacl pacu Fbl Fbu Fhu sxu Bwl Bwu h3l h3u h4u h5l 
      h5u h6l h6u h7l h7u h8l h8u h9u h10u h11l h11u hep hpl hpu hFbl hFbu hFhu hsx hBwl hBwu h3lp h5lp h6lp h7lp h8lp h11lp hplp hFblp sc kc rc ks sr kr 
      rr hsd hkd hrd nscl nscu nkc nrcl nks nirc nksrc eks gks hnscl hnscu hnkc hnrcl hnks hnirc hnksrc heks hsr hrr hgks hgks0 Lc hLc ncl ncu hncl hncu cZ 
      cW cZ4 cW2 c26 c2 c313 c33 c5 c523 c59 c218 c6Z c4Z c2Z cb2Z cbZ cbW c9a c9b c9c c7 mcZ mcW mcZ4 mcW2 mc26 mc2 mc313 mc33 mc5 mc523 mc59 mc218 mc6Z 
      mc4Z mc2Z mcb2Z mcbZ mcbW mc9a mc9b mc9c mc7 E2u Z2l Z2u EWu Wl Wu Zs D23l D23u cE2 cZ2l cZ2u cEW cWl cWu cWlp cZs cZsp cD23l cD23lp cD23u cWs t02u 
      t03u lbu lhu w21u w31u w23au w23bu w23u k3wu nu1 nu2 nuu r31 r32 r3u q4u q5u k5fu p10u p12u p13u p20u p21u ct02 ct03 clb clh cw21 cw31 cw23a cw23b 
      cw23 ck3w cnu1 cnu2 cnu cr31 cr32 cr3 cq4 cq5 ck5f cp10 cp12 cp13 cp20 cp21 p12k3wu p13k3wu q4p12u q4p13u qa qb q4k5u qc qd q4k5p12u qe qf q4k5p13u 
      cp12k3w cp13k3w cq4p12 cq4p13 cqa cqb cq4k5 cqc cqd cq4k5p12 cqe cqf cq4k5p13 wcb epsu K4u zr x1l xu k5su dlow cwcb cK4 cK41 czr cx1l cxu cx1lp ck5s 
      cdlow cdlowp rks ir δ1 twu wq eE Lr Ll Lu mx L1u T2u T3u L1l y0r y2r y3r crks cir cd1 ctw ctw1 cwq ceE cLr cLrn cepsu cLl cLu cmx cL1u cL1u0 lr n1l n2 n3 s1 clr cn1l cn2 cn20 cn3 cn30 cT2u 
      cT2u0 cT3u cT3u0 cs1 cL1l cL1lp cy0 cy2d cy2 cy3d cy3 cy0r cy2r cy3r q01 m1u mue muc cq01 cm1u cmm cmue cmuc
      k1e k1f k1c k1g k1s k2e k2f k2c k2g k2s k3e k3c k3g k3s k4c k4e k4f j4c j4e j4f k5e k5c gBe gBf gBc sBe sBf sBc dB
      a1e a1f a1c a2e a2f a2c r3e r3f r3c a3e a3f a3c rA rB ea eb ecn ec muu vE vF vC bE1 bE2 bE3 de dc c0u e0u
      hk1e hk1f hk1c hk1g hk1s hk2e hk2f hk2c hk2g hk2s hmuu hep1 hmu1 hmA hk3g hk3s hk3c hk3e hk4c hk4e hk4f hj4c hj4e hj4f hk5e hk5c
      hgBe hgBf hgBc hsBe hsBf hsBc hdB hdB0 hrA hea hecn hrB heb hec hLl0 ha1e ha1f ha1c ha2e ha2f ha2c hr3e hr3f hr3c ha3e ha3f ha3c
      nn1e nn1f nn1c nn2e nn2f nn2c nn3e nn3f nn3c hvEp hvFp hvCp hE1 hE2 hE3 hvE hvF hvC hde hdc hc0 he0 hmain
  exact lay_qa_root ρ u (hρ 0) (hρ 1) (hρ 2) lB lc lw lv rb Lb Bb Hb crb hLb hBb hHb cqbb U Bl Hu rs rl hU hBm hH hrs0 hsl hs hl hrs1
    Bu dsep dl hBuN hδ cdl0 cdl1 hdl2r cHB Aw Bwl Cw ws wl hAw hBw hCw hwsl hws hwl hws0 hws1 hwl1
    Av Bvl Cv vs vl hAv hBv hCv hvsl hvs hvl rhoL eL0 eL1 eL2 hL1 hL2 cf0 cf1 cf2 wL0 wL1 wL2 cfs hLS hSLc hSL zp hp hSS hLL

end EKL6.L323

#print axioms EKL6.L323.lay_point7M

