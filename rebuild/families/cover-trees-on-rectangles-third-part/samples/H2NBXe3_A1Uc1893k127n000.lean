import H2E3MixHRV1
import H2NBXe3_A1Uc1893k127n000_b0
import H2NBXe3_A1Uc1893k127n000_b1

set_option Elab.async false

noncomputable section

namespace H2NBXe3_A1Uc1893k127n000
open H2E3MixHR

/-- six-cone bands (e3 skipped) over [17/4, 1089/256] x [20005/2048, 20163/2048] -/
noncomputable def bt : BandTreeE3 := (BandTreeE3.split (5140295916603608815108096) (BandTreeE3.leaf H2NBXe3_A1Uc1893k127n000_b0.cert) (BandTreeE3.leaf H2NBXe3_A1Uc1893k127n000_b1.cert))

theorem bt_ok : checkBandsE3 (11808867686225906562498560) (11902134424262582055469056) bt (5137934733362173992501248) (5142657099845043637714944) = true :=
  (bandSplitE3_ok (by decide) (by decide) (bandLeafE3_ok (by decide) (by decide) (by decide) (by decide) H2NBXe3_A1Uc1893k127n000_b0.cert_ok) (bandLeafE3_ok (by decide) (by decide) (by decide) (by decide) H2NBXe3_A1Uc1893k127n000_b1.cert_ok))

end H2NBXe3_A1Uc1893k127n000
