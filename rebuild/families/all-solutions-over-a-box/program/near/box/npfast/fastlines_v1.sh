#!/bin/bash
set -u
S=$1; [ -f $S/UD.lean ] || { echo "FASTLINES no UD in $S"; exit 2; }
grep -q '^import KT4F.PosV1' $S/UD.lean || awk 'NR == 1 {print; print "import KT4F.PosV1"; print "import KT4F.CokV1"; next} {print}' $S/UD.lean > $S/UD.lean.fl && mv $S/UD.lean.fl $S/UD.lean
tot=0
for B in $S/B*.lean; do
  [ -f "$B" ] || continue
  awk '
    function out(s) {print s}
    {L[NR] = $0} END {
      i = 1; c1 = c2 = c3 = c4 = c5 = c6 = 0
      while (i <= NR) {
        l = L[i]; n = (i < NR) ? L[i + 1] : ""
        if (l == "theorem cok : ∃ e : Nat → Int, O3P1.TM4.KDataTC.ellOK4EC D e = true :=" && n == "  ⟨ell, HKD.KTC.ellOK4EC_of_ellOK4PPEC D ell (by decide +kernel)⟩") {
          out("theorem cok : ∃ e : Nat → Int, O3P1.TM4.KDataTC.ellOK4EC D e = true := by"); out("  first"); out("  | exact KT4F.cokC_of_fast D (by decide +kernel)")
          out("  | exact ⟨ell, HKD.KTC.ellOK4EC_of_ellOK4PPEC D ell (by decide +kernel)⟩"); c1++; i += 2; continue }
        if (l == "theorem cnz : HKD.T43KC.nzT43C D kfR.ex = true ∧ HKD.T43KC.nzT43C D kfR.ey = true :=" && n == "  ⟨by decide +kernel, by decide +kernel⟩") {
          out(l); out("  ⟨(by first | exact KT4F.nzT43C_of_fast D kfR.ex (by decide +kernel) | decide +kernel), (by first | exact KT4F.nzT43C_of_fast D kfR.ey (by decide +kernel) | decide +kernel)⟩"); c2++; i += 2; continue }
        if (l == "theorem cnzL : HKD.T43KC.nzT43C D kfR.eL = true := by" && n == "  decide +kernel") {
          out(l); out("  first"); out("  | exact KT4F.nzT43C_of_fast D kfR.eL (by decide +kernel)"); out("  | decide +kernel"); c3++; i += 2; continue }
        if (l == "theorem kpos : HKD.T43KC.posT43C D KILL = true := by" && n == "  decide +kernel") {
          out(l); out("  first"); out("  | exact KT4F.posT43C_of_fast D KILL (by decide +kernel)"); out("  | decide +kernel"); c4++; i += 2; continue }
        if (l == "theorem kpos : HKD.T43K.posT43 D KILL = true := by" && n == "  decide +kernel") {
          out(l); out("  first"); out("  | exact KT4F.posT43_of_fast D KILL (by decide +kernel)"); out("  | decide +kernel"); c5++; i += 2; continue }
        if (l == "theorem cPh : HKD.T43KC.posT43C D") {
          j = i; while (j <= NR && L[j] !~ /:= by$/) {out(L[j]); j++}
          if (j <= NR) out(L[j])
          if (j + 1 <= NR && L[j + 1] == "  decide +kernel") {out("  first"); out("  | exact KT4F.posT43C_of_fast D _ (by decide +kernel)"); out("  | decide +kernel"); c6++; i = j + 2; continue }
          i = j + 1; continue }
        out(l); i++
      }
      printf "%d %d %d %d %d %d\n", c1, c2, c3, c4, c5, c6 > "/dev/stderr"
    }' "$B" > "$B.fl" 2> "$B.flc" && mv "$B.fl" "$B"
  read a b c d e f < "$B.flc"; mv "$B.flc" "$B.flcount"
  tot=$((tot + a + b + c + d + e + f))
  echo "FASTLINES $(basename $B): cok $a cnz $b cnzL $c kposC $d kposS $e cPh $f"
done
echo "FASTLINES $S total $tot"
if [ "${ROWSHIFT:-1}" = 1 ]; then bash "$(dirname "$0")/rowshift_v2.sh" "$S" || exit 3; fi
exit 0
