import PT.T2e
import K40W.PartV2
import K40W.MissV2
import K40S.Nat1
import K40S.Nat2

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# `K40S.Ev2C` (c127hU1lo2, 2026-12-23): native `ev2` (as `K40S.Ev2N`) WITH the kernel cost of p1hr1c357's `K40R.NatV1` (units of .1 ms: region 2, T1 fails 8, no value 15,
one letter missing 40, all three letters 22 + 20 per variant of T2 that is tried, worst letter first), and the run of one case with these costs (stop level `km`, as `K40R.rundN`); no theorem.
-/

namespace K40S.Ev2C

open PT PT.L35 K40W K40W.Flt

nativize rgN := PT.T1b.rg
nativize t1N := PT.T1b.ck0, PT.T1b.ckp, PT.T1b.ckq, PT.T1b.ckj, PT.T1b.st, PT.T1b.ck, PT.T1b.dd, PT.T1b.Ep, PT.T1b.Eq, PT.T1b.Ej
nativize2 t2N via PT.T2c.T2I.t := PT.T2c.cvp, PT.T2c.cvq, PT.T2c.cvj, PT.T2c.inpp, PT.T2c.inpq, PT.T2c.inpj
nativize t2vN := PT.T2v.ckD, PT.T2v.kP, PT.T2v.kM
nativize szN := K40W.Miss.sz

def vk (cv : Bool) (inp : PT.T2v.V2I) : Bool × Bool × Bool := let (cD, kP, kM) := t2vN inp; (cv && cD, kP, kM)

def ev2C (x : PT.T2c.T2I) : Option (ℕ × ℕ) × ℕ :=
  let t := PT.T2c.T2I.t x
  let old : Option (ℕ × ℕ) := some (PT.T1b.T1I.old t, 15)
  if rgN t then (old, 2) else
  let (ck0, ckp, ckq, ckj, st, ck, dd, ep, eq, ej) := t1N t
  if !ck0 then (none, 8) else
  let miss (v kP kM : Bool) : Option (ℕ × ℕ) × ℕ := if v && kP && kM then (old, 40) else (none, 40)
  match ckp, ckq, ckj with
  | true, true, true =>
    let (cvp, cvq, cvj, ip, iq, ij) := t2N x
    let (vp, pP, pM) := vk cvp ip
    let (vq, qP, qM) := vk cvq iq
    let (vj, jP, jM) := vk cvj ij
    let dc (b m : ℕ) (v k : Bool) : ℕ := if b &&& m == m then 0 else if v && k then m else 0
    let ct (b : ℕ × ℕ) (m m' : ℕ) : ℕ := if b.1 &&& m == m && b.1 &&& m' == m' then b.2 else b.2 + 20
    let sp (b : ℕ × ℕ) : ℕ × ℕ := (b.1 ||| (dc b.1 9 vp pP ||| dc b.1 6 vp pM), ct b 9 6)
    let sq (b : ℕ × ℕ) : ℕ × ℕ := (b.1 ||| (dc b.1 3 vq qP ||| dc b.1 12 vq qM), ct b 3 12)
    let sj (b : ℕ × ℕ) : ℕ × ℕ := (b.1 ||| (dc b.1 5 vj jP ||| dc b.1 10 vj jM), ct b 5 10)
    let d : ℕ × ℕ := (if ck then dd else 0, 22)
    let d := if eq ≤ ep && ej ≤ ep then sj (sq (sp d)) else if ej ≤ eq then sj (sp (sq d)) else sq (sp (sj d))
    (some (st, d.1), d.2)
  | true, true, false => let (_, _, cvj, _, _, ij) := t2N x; let (v, a, b) := vk cvj ij; miss v a b
  | true, false, true => let (_, cvq, _, _, iq, _) := t2N x; let (v, a, b) := vk cvq iq; miss v a b
  | false, true, true => let (cvp, _, _, ip, _, _) := t2N x; let (v, a, b) := vk cvp ip; miss v a b
  | _, _, _ => (none, 15)

/-- k40Leaf1's `K40W.Miss.ev3` = region test, then the size test `sz` (dead, cost 10 = 1 ms, an ESTIMATE), then `ev2` -/
def ev3C (x : PT.T2c.T2I) : Option (ℕ × ℕ) × ℕ :=
  let t := PT.T2c.T2I.t x
  if rgN t then (some (PT.T1b.T1I.old t, 15), 2) else if szN t then (some (PT.T1b.T1I.old t, 15), 10) else ev2C x

/-- switch: true = ev3, false = ev2 -/
def EV3 : Bool := true

def evwC (M : T1b.MB1) (N : T2c.MB2) (n : Nk) (o : Option ℕ) : Option (ℕ × ℕ) × ℕ :=
  if n.k ≤ 30 then
    let um := kM n
    if um &&& WM == 0 then (if EV3 then ev3C else ev2C) ⟨⟨M, kA n, kB n, um, o.getD 0⟩, N⟩ else (none, 1)
  else (none, 1)

/-- state of a run: output list, number of evaluations, cost -/
abbrev RS := List Nk × ℕ × ℕ

partial def rundC (M : T1b.MB1) (N : T2c.MB2) (km m : ℕ) (n : Nk) (o : Option (ℕ × ℕ)) (st : RS) : RS :=
  if m = 0 then (n :: st.1, st.2) else
  let e := evwC M N n (o.map Prod.fst)
  let c := (st.2.1 + 1, st.2.2 + e.2)
  let q (o : Option (ℕ × ℕ)) (s : RS) : RS :=
    rundC M N km (m - 1) (cutK n 0) o (rundC M N km (m - 1) (cutK n 1) o (rundC M N km (m - 1) (cutK n 2) o (rundC M N km (m - 1) (cutK n 3) o s)))
  match e.1 with
  | none => if km ≤ n.k then (n :: st.1, c) else q o (st.1, c)
  | some r =>
    let k := match o with
      | none => 15 ^^^ (15 &&& r.2)
      | some p => if cpW p.1 r.1 then p.2 ^^^ (p.2 &&& r.2) else 15 ^^^ (15 &&& r.2)
    if k == 0 then (st.1, c) else if km ≤ n.k then (n :: st.1, c) else q (some (r.1, k)) (st.1, c)

/-- one case on a list of squares: output list, evaluations, cost -/
def runAC (Q : Rec) (km : ℕ) (a : Cas) (X : List Nk) : RS :=
  let M := withL Q.M1 a.l1 a.l2 a.ys
  X.foldr (fun n st => rundC M Q.M2 km 30 n none st) ([], 0, 0)

end K40S.Ev2C
