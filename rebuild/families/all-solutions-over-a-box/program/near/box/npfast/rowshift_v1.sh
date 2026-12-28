#!/bin/bash
set -u
S=$1; tot=0
for B in $S/B*.lean; do
  [ -f "$B" ] || continue
  awk '{L[NR] = $0} END {
      i = 1; a = b = c = d = e = 0
      while (i <= NR) {
        l = L[i]
        if (l ~ /^noncomputable def FL : List CE := /) {
          j = i + 1; while (j <= NR && L[j] !~ /^noncomputable def D : /) j++
          if (j <= NR && L[j] ~ /^noncomputable def D : O3P1\.TM4\.KDataTC :=$/) {k = i; while (k <= NR && L[k] != "") k++; i = k; a++; continue}
        }
        if (l == "  { k := 3, n := 7, F := fun r => FL.getD r (CE.cst 0 0)," && i > 1 && L[i - 1] == "noncomputable def D : O3P1.TM4.KDataTC :=") {print "  { k := 3, n := 7, F := fun r => kfR.F r,"; b++; i++; continue}
        if (l ~ /^noncomputable def KILL : CE := /) {
          j = i + 1; kc = ""; while (j <= NR && j < i + 80) {if (L[j] ~ /^theorem killEq : kfR\.kill [0-9]+ = KILL :=$/) {split(L[j], w, " "); kc = w[5]; break}; if (L[j] ~ /^end /) break; j++}
          if (kc != "" && cub == 1) {print "noncomputable def KILL : CE := kfR.kill " kc; c++; i++; continue}
        }
        if (l == "noncomputable def D : O3P1.TM4.KDataTC :=") cub = 1
        if (l ~ /^noncomputable def D : / && l != "noncomputable def D : O3P1.TM4.KDataTC :=") cub = 0
        if (l == "theorem cTF : ∀ r < D.n, D.F r = kfR.F r :=" && L[i + 1] == "  NPTL1.CEQ.rows_eq_of_all 7 (fun r => D.F r) (fun r => kfR.F r) (by decide +kernel)" && cub == 1) {print "theorem cTF : ∀ r < D.n, D.F r = kfR.F r := fun _ _ => rfl"; d++; i += 2; continue}
        if (l ~ /^theorem killEq : kfR\.kill [0-9]+ = KILL :=$/ && L[i + 1] == "  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)" && cub == 1) {sub(/ :=$/, " := rfl", l); print l; e++; i += 2; continue}
        print l; i++
      }
      printf "%d %d %d %d %d\n", a, b, c, d, e > "/dev/stderr"
    }' "$B" > "$B.rs" 2> "$B.rsc" && mv "$B.rs" "$B"
  read a b c d e < "$B.rsc"; mv "$B.rsc" "$B.rscount"
  tot=$((tot + a + b + c + d + e))
  echo "ROWSHIFT $(basename $B): FL $a F $b KILL $c cTF $d killEq $e"
done
echo "ROWSHIFT $S total $tot"
