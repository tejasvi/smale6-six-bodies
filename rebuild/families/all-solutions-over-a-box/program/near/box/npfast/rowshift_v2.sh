#!/bin/bash
set -u
S=$1; tot=0
for B in $S/B*.lean; do
  [ -f "$B" ] || continue
  awk '{L[NR] = $0} END {
      i = 1; nc = ns = nl = 0
      while (i <= NR) {
        if (L[i] !~ /^namespace /) {print L[i]; i++; continue}
        j = i + 1; while (j <= NR && L[j] !~ /^end /) j++
        typ = ""; sh = ""; kc = ""; kcs = ""; hasFL = hasF = hasK = hasT = hasE = 0
        for (k = i; k <= j && k <= NR; k++) {
          x = L[k]
          if (x == "noncomputable def D : O3P1.TM4.KDataTC :=") typ = "C"
          if (x == "noncomputable def D : HA1.GK.TM2.KDataT :=") typ = "S"
          if (x ~ /^noncomputable def FL : List CE := /) hasFL = 1
          if (x == "  { k := 3, n := 7, F := fun r => FL.getD r (CE.cst 0 0),") hasF = 1
          if (x ~ /^noncomputable def KILL : CE := \(/) hasK = 1
          if (x ~ /^theorem killEq : kfR\.kill [0-9]+ = KILL :=$/ && L[k + 1] == "  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)") {split(x, w, " "); kc = w[5]; hasE = 1}
          if (x ~ /^theorem killEq : csubst \(NPTL1\.PT2\.shF [0-9]+ [0-9]+ [0-9]+ Qs\) \(kfR\.kill [0-9]+\) = KILL :=$/ && L[k + 1] == "  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)") {kcs = x; sub(/^theorem killEq : /, "", kcs); sub(/ = KILL :=$/, "", kcs); hasE = 1}
          if (x ~ /^theorem cTF : .* :=$/ && L[k + 1] ~ /^  NPTL1\.CEQ\.rows_eq_of_all 7 \(fun r => D\.F r\) \(fun r => .*\) \(by decide \+kernel\)$/) {
            hasT = 1; sh = L[k + 1]; sub(/^  NPTL1\.CEQ\.rows_eq_of_all 7 \(fun r => D\.F r\) \(fun r => /, "", sh); sub(/\) \(by decide \+kernel\)$/, "", sh) }
        }
        ok = 0
        if (typ == "C" && sh == "kfR.F r" && kc != "") {fF = "kfR.F r"; fK = "kfR.kill " kc; ok = 1}
        if (typ == "S" && sh ~ /^csubst \(NPTL1\.PT2\.shF [0-9]+ [0-9]+ [0-9]+ Qs\) \(kfR\.F r\)$/ && kcs != "") {
          fF = sh; fK = kcs; p1 = sh; sub(/ \(kfR\.F r\)$/, "", p1); p2 = kcs; sub(/ \(kfR\.kill [0-9]+\)$/, "", p2); ok = (p1 == p2) }
        if (!(ok && hasFL && hasF && hasK && hasT && hasE)) {for (k = i; k <= j && k <= NR; k++) print L[k]; if (typ != "") nl++; i = j + 1; continue}
        k = i
        while (k <= j && k <= NR) {
          x = L[k]
          if (x ~ /^noncomputable def FL : List CE := /) {while (k <= j && L[k] != "") k++; continue}
          if (x == "  { k := 3, n := 7, F := fun r => FL.getD r (CE.cst 0 0),") {print "  { k := 3, n := 7, F := fun r => " fF ","; k++; continue}
          if (x ~ /^noncomputable def KILL : CE := \(/) {print "noncomputable def KILL : CE := " fK; k++; while (k <= j && L[k] != "") k++; continue}
          if (x ~ /^theorem cTF : .* :=$/ && L[k + 1] ~ /^  NPTL1\.CEQ\.rows_eq_of_all 7 /) {print x " fun _ _ => rfl"; k += 2; continue}
          if (x ~ /^theorem killEq : .* = KILL :=$/ && L[k + 1] == "  NPTL1.CEQ.ceBEq_sound _ _ (by decide +kernel)") {print x " rfl"; k += 2; continue}
          print x; k++
        }
        if (typ == "C") nc++; else ns++
        i = j + 1
      }
      printf "%d %d %d\n", nc, ns, nl > "/dev/stderr"
    }' "$B" > "$B.rs" 2> "$B.rsc" && mv "$B.rs" "$B"
  read a b c < "$B.rsc"; mv "$B.rsc" "$B.rscount"
  tot=$((tot + a + b))
  echo "ROWSHIFT2 $(basename $B): records cubic $a shifted $b left $c"
done
echo "ROWSHIFT2 $S total $tot"
