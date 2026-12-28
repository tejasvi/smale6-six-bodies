{ if ($0 == "import HPB.CseTR3_ok") { print "import HPX.CseTR3_ok"; print "import HPX.TipR3V1"; print "import HPX." mod; print "import HPBIN.InnerRV1"; next }
  if ($0 == "import HPBIN.InnerSV1") next
  gsub("HPBE\\." pf, "LBHCB1.TIPB." pf); gsub(/HPB\.CseTR3\./, "HPX.CseTR3."); gsub(/HPB\.ChTR3\./, "HPX.ChTR3.")
  gsub(/okI_of_chk iTR3 /, "HPBIN.okR_inner (HPX.tTR3 HPX." mod ".n" p " HPX." mod ".ok" p ") ")
  gsub(/ ChTR3\.hwf ChTR3\.hout ChTR3\.prog_ok ChTR3\.out_len /, " HPX.ChTR3.hwf HPX.ChTR3.hout HPX.ChTR3.prog_ok HPX.ChTR3.out_len ")
  gsub(/triHold_cell iTR3 bTR3 L o/, "HPX.hold_TR3 HPX." mod ".n" p " HPX." mod ".ok" p " L o")
  gsub(/\(chTR3 /, "(HPX." mod ".ch" p " "); gsub(/ chTR3 /, " HPX." mod ".ch" p " "); gsub(/ chTR3 /, " HPX." mod ".ch" p " "); gsub(/ chTR3\)/, " HPX." mod ".ch" p ")"); gsub(/\(chTR3\)/, "(HPX." mod ".ch" p ")"); sub(/ chTR3$/, " HPX." mod ".ch" p); print }
