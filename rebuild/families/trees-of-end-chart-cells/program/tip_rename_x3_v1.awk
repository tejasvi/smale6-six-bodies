BEGIN { tx = "(RRP.tTX3 " inst ".nTX3 " inst ".okTX3 " inst ".keTX3 " inst ".kfTX3 " inst ".heTX3 " inst ".hfTX3)"; hx = "RRP.hold_TX3 " inst ".nTX3 " inst ".okTX3 " inst ".keTX3 " inst ".kfTX3 " inst ".heTX3 " inst ".hfTX3 L o" }
{ if ($0 == "import HPB.CseTW3_ok") { print "import RRP.CseTW3_ok"; print "import RRP.TipX3V1"; print "import " inst; next }
  if ($0 ~ /^import HPB\.ChartsF/) { print "import " inst; next }
  gsub("HPBE\\." pf, "LBHCB1.TIPB." pf); gsub("HPB\\.CseTW3\\.", "RRP.CseTW3."); gsub("HPB\\.ChTW3\\.", "RRP.ChTW3.");
  gsub("okI_of_chk iTW3 ", "okT_of_chk " tx " ");
  gsub(" ChTW3\\.hwf ChTW3\\.hout ChTW3\\.prog_ok ChTW3\\.out_len ", " RRP.ChTW3.hwf RRP.ChTW3.hout RRP.ChTW3.prog_ok RRP.ChTW3.out_len ");
  gsub("triHold_cell iTW3 bTW3 L o", hx);
  gsub("\\(chTW3 ", "(" inst ".chTX3 "); gsub(" chTW3 ", " " inst ".chTX3 "); gsub(" chTW3 ", " " inst ".chTX3 ");
  gsub(" chTW3\\)", " " inst ".chTX3)"); gsub("\\(chTW3\\)", "(" inst ".chTX3)"); sub(" chTW3$", " " inst ".chTX3"); print }
