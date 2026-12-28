{ if ($0 == "import HPB.Cse" ch "_ok") { print "import RRP.Cse" ch "_ok"; print "import RRP.HoldTV1"; print "import " inst; next }
  if ($0 ~ /^import HPB\.ChartsF/) { print "import " inst; next }
  gsub("HPBE\\." pf, "LBHCB1.TIPB." pf); gsub("HPB\\.Cse" ch "\\.", "RRP.Cse" ch "."); gsub("HPB\\.Ch" ch "\\.", "RRP.Ch" ch ".");
  gsub("okI_of_chk i" ch " ", "okT_of_chk (RRP.t" ch " " inst ".n" ch " " inst ".ok" ch ") ");
  gsub(" Ch" ch "\\.hwf Ch" ch "\\.hout Ch" ch "\\.prog_ok Ch" ch "\\.out_len ", " RRP.Ch" ch ".hwf RRP.Ch" ch ".hout RRP.Ch" ch ".prog_ok RRP.Ch" ch ".out_len ");
  gsub("triHold_cell i" ch " b" ch " L o", "RRP.hold_" ch " " inst ".n" ch " " inst ".ok" ch " L o");
  gsub("\\(ch" ch " ", "(" inst ".ch" ch " "); gsub(" ch" ch " ", " " inst ".ch" ch " "); gsub(" ch" ch " ", " " inst ".ch" ch " ");
  gsub(" ch" ch "\\)", " " inst ".ch" ch ")"); gsub("\\(ch" ch "\\)", "(" inst ".ch" ch ")"); sub(" ch" ch "$", " " inst ".ch" ch); print }
