import HpG354T.PairPackV1
import HX97P.MN9.D000
import HX97P.MN9.D001
import HX97P.MN9.D002
import HX97P.MN9.D003
import HX97P.MN9.D004
import HX97P.MN9.D005
import HX97P.MN9.D006
import HX97P.MN9.D007
import HX97P.MN9.D008
import HX97P.MN9.D009
import HX97P.MN9.D010
import HX97P.MN9.D011
import HX97P.MN9.D012
import HX97P.MN9.D013
import HX97P.MN9.D014
import HX97P.MN9.D015
import HX97P.MN9.D016
import HX97P.MN9.D017
import HX97P.MN9.D018
import HX97P.MN9.D019
import HX97P.MN9.D020
import HX97P.MN9.D021
import HX97P.MN9.D022
import HX97P.MN9.D023
import HX97P.MN9.D024
import HX97P.MN9.D025
import HX97P.MN9.D026
import HX97P.MN9.D027
import HX97P.MN9.D028
import HX97P.MN9.D029
import HX97P.MN9.D030
import HX97P.MN9.D031
import HX97P.MN9.D032
import HX97P.MN9.D033
import HX97P.MN9.D034
import HX97P.MN9.D035
import HX97P.MN9.D036
import HX97P.MN9.D037
import HX97P.MN9.D038
import HX97P.MN9.D039
import HX97P.MN9.D040
import HX97P.MN9.D041
import HX97P.MN9.D042
import HX97P.MN9.D043
import HX97P.MN9.D044
import HX97P.MN9.D045
import HX97P.MN9.D046
import HX97P.MN9.D047
import HX97P.MN9.D048
import HX97P.MN9.D049
import HX97P.MN9.D050
import HX97P.MN9.D051
import HX97P.MN9.D052
import HX97P.MN9.D053
import HX97P.MN9.D054
import HX97P.MN9.D055
import HX97P.MN9.D056
import HX97P.MN9.D057

set_option maxRecDepth 100000

namespace HX97P.MN9.L
open HpG354L.PackV1 HpG354T.PairPackV1

noncomputable def Ls : List (List Nat) := [HX97P.MN9.D000.D, HX97P.MN9.D001.D, HX97P.MN9.D002.D, HX97P.MN9.D003.D, HX97P.MN9.D004.D, HX97P.MN9.D005.D, HX97P.MN9.D006.D, HX97P.MN9.D007.D, HX97P.MN9.D008.D, HX97P.MN9.D009.D, HX97P.MN9.D010.D, HX97P.MN9.D011.D, HX97P.MN9.D012.D, HX97P.MN9.D013.D, HX97P.MN9.D014.D, HX97P.MN9.D015.D, HX97P.MN9.D016.D, HX97P.MN9.D017.D, HX97P.MN9.D018.D, HX97P.MN9.D019.D, HX97P.MN9.D020.D, HX97P.MN9.D021.D, HX97P.MN9.D022.D, HX97P.MN9.D023.D, HX97P.MN9.D024.D, HX97P.MN9.D025.D, HX97P.MN9.D026.D, HX97P.MN9.D027.D, HX97P.MN9.D028.D, HX97P.MN9.D029.D, HX97P.MN9.D030.D, HX97P.MN9.D031.D, HX97P.MN9.D032.D, HX97P.MN9.D033.D, HX97P.MN9.D034.D, HX97P.MN9.D035.D, HX97P.MN9.D036.D, HX97P.MN9.D037.D, HX97P.MN9.D038.D, HX97P.MN9.D039.D, HX97P.MN9.D040.D, HX97P.MN9.D041.D, HX97P.MN9.D042.D, HX97P.MN9.D043.D, HX97P.MN9.D044.D, HX97P.MN9.D045.D, HX97P.MN9.D046.D, HX97P.MN9.D047.D, HX97P.MN9.D048.D, HX97P.MN9.D049.D, HX97P.MN9.D050.D, HX97P.MN9.D051.D, HX97P.MN9.D052.D, HX97P.MN9.D053.D, HX97P.MN9.D054.D, HX97P.MN9.D055.D, HX97P.MN9.D056.D, HX97P.MN9.D057.D]

theorem hS : PShardsOk 1 (-1) (-1) 1 (-1) 1048576 Ls := pshardsOk_cons HX97P.MN9.D000.ok (pshardsOk_cons HX97P.MN9.D001.ok (pshardsOk_cons HX97P.MN9.D002.ok (pshardsOk_cons HX97P.MN9.D003.ok (pshardsOk_cons HX97P.MN9.D004.ok (pshardsOk_cons HX97P.MN9.D005.ok (pshardsOk_cons HX97P.MN9.D006.ok (pshardsOk_cons HX97P.MN9.D007.ok (pshardsOk_cons HX97P.MN9.D008.ok (pshardsOk_cons HX97P.MN9.D009.ok (pshardsOk_cons HX97P.MN9.D010.ok (pshardsOk_cons HX97P.MN9.D011.ok (pshardsOk_cons HX97P.MN9.D012.ok (pshardsOk_cons HX97P.MN9.D013.ok (pshardsOk_cons HX97P.MN9.D014.ok (pshardsOk_cons HX97P.MN9.D015.ok (pshardsOk_cons HX97P.MN9.D016.ok (pshardsOk_cons HX97P.MN9.D017.ok (pshardsOk_cons HX97P.MN9.D018.ok (pshardsOk_cons HX97P.MN9.D019.ok (pshardsOk_cons HX97P.MN9.D020.ok (pshardsOk_cons HX97P.MN9.D021.ok (pshardsOk_cons HX97P.MN9.D022.ok (pshardsOk_cons HX97P.MN9.D023.ok (pshardsOk_cons HX97P.MN9.D024.ok (pshardsOk_cons HX97P.MN9.D025.ok (pshardsOk_cons HX97P.MN9.D026.ok (pshardsOk_cons HX97P.MN9.D027.ok (pshardsOk_cons HX97P.MN9.D028.ok (pshardsOk_cons HX97P.MN9.D029.ok (pshardsOk_cons HX97P.MN9.D030.ok (pshardsOk_cons HX97P.MN9.D031.ok (pshardsOk_cons HX97P.MN9.D032.ok (pshardsOk_cons HX97P.MN9.D033.ok (pshardsOk_cons HX97P.MN9.D034.ok (pshardsOk_cons HX97P.MN9.D035.ok (pshardsOk_cons HX97P.MN9.D036.ok (pshardsOk_cons HX97P.MN9.D037.ok (pshardsOk_cons HX97P.MN9.D038.ok (pshardsOk_cons HX97P.MN9.D039.ok (pshardsOk_cons HX97P.MN9.D040.ok (pshardsOk_cons HX97P.MN9.D041.ok (pshardsOk_cons HX97P.MN9.D042.ok (pshardsOk_cons HX97P.MN9.D043.ok (pshardsOk_cons HX97P.MN9.D044.ok (pshardsOk_cons HX97P.MN9.D045.ok (pshardsOk_cons HX97P.MN9.D046.ok (pshardsOk_cons HX97P.MN9.D047.ok (pshardsOk_cons HX97P.MN9.D048.ok (pshardsOk_cons HX97P.MN9.D049.ok (pshardsOk_cons HX97P.MN9.D050.ok (pshardsOk_cons HX97P.MN9.D051.ok (pshardsOk_cons HX97P.MN9.D052.ok (pshardsOk_cons HX97P.MN9.D053.ok (pshardsOk_cons HX97P.MN9.D054.ok (pshardsOk_cons HX97P.MN9.D055.ok (pshardsOk_cons HX97P.MN9.D056.ok (pshardsOk_cons HX97P.MN9.D057.ok (pshardsOk_nil 1 (-1) (-1) 1 (-1) 1048576))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end HX97P.MN9.L
