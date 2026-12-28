import PMZ.KillZV3
import PMSLAB.PW_d1_1o2_3o4RecV1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace PMSLAB.PW_d1_1o2_3o4
open PTM PTMCore1 PMZ
/-- the parts of the row box for the classes 212 214 216 -/
def PB0 : List (List Int × List Nat) := [([(Int.ofNat (nat_lit 585467951558164480)), (Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 585467951558164480)), (Int.ofNat (nat_lit 891712726219358208)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 585467951558164480)), (Int.ofNat (nat_lit 909727124728840192)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 585467951558164480)), (Int.ofNat (nat_lit 927741523238322176)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 585467951558164480)), (Int.ofNat (nat_lit 945755921747804160)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 585467951558164480)), (Int.ofNat (nat_lit 963770320257286144)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 585467951558164480)), (Int.ofNat (nat_lit 981784718766768128)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 585467951558164480)), (Int.ofNat (nat_lit 999799117276250112)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 603482350067646464)), (Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 603482350067646464)), (Int.ofNat (nat_lit 891712726219358208)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 603482350067646464)), (Int.ofNat (nat_lit 909727124728840192)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 603482350067646464)), (Int.ofNat (nat_lit 927741523238322176)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 603482350067646464)), (Int.ofNat (nat_lit 945755921747804160)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 603482350067646464)), (Int.ofNat (nat_lit 963770320257286144)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 603482350067646464)), (Int.ofNat (nat_lit 981784718766768128)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 603482350067646464)), (Int.ofNat (nat_lit 999799117276250112)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 621496748577128448)), (Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 621496748577128448)), (Int.ofNat (nat_lit 891712726219358208)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 621496748577128448)), (Int.ofNat (nat_lit 909727124728840192)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 621496748577128448)), (Int.ofNat (nat_lit 927741523238322176)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 621496748577128448)), (Int.ofNat (nat_lit 945755921747804160)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 621496748577128448)), (Int.ofNat (nat_lit 963770320257286144)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 621496748577128448)), (Int.ofNat (nat_lit 981784718766768128)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 621496748577128448)), (Int.ofNat (nat_lit 999799117276250112)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 639511147086610432)), (Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 639511147086610432)), (Int.ofNat (nat_lit 891712726219358208)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 639511147086610432)), (Int.ofNat (nat_lit 909727124728840192)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 639511147086610432)), (Int.ofNat (nat_lit 927741523238322176)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 639511147086610432)), (Int.ofNat (nat_lit 945755921747804160)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 639511147086610432)), (Int.ofNat (nat_lit 963770320257286144)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 639511147086610432)), (Int.ofNat (nat_lit 981784718766768128)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 639511147086610432)), (Int.ofNat (nat_lit 999799117276250112)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 657525545596092416)), (Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 657525545596092416)), (Int.ofNat (nat_lit 891712726219358208)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 657525545596092416)), (Int.ofNat (nat_lit 909727124728840192)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 657525545596092416)), (Int.ofNat (nat_lit 927741523238322176)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 657525545596092416)), (Int.ofNat (nat_lit 945755921747804160)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 657525545596092416)), (Int.ofNat (nat_lit 963770320257286144)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 657525545596092416)), (Int.ofNat (nat_lit 981784718766768128)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 657525545596092416)), (Int.ofNat (nat_lit 999799117276250112)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 675539944105574400)), (Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 675539944105574400)), (Int.ofNat (nat_lit 891712726219358208)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 675539944105574400)), (Int.ofNat (nat_lit 909727124728840192)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 675539944105574400)), (Int.ofNat (nat_lit 927741523238322176)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 675539944105574400)), (Int.ofNat (nat_lit 945755921747804160)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 675539944105574400)), (Int.ofNat (nat_lit 963770320257286144)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 675539944105574400)), (Int.ofNat (nat_lit 981784718766768128)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 675539944105574400)), (Int.ofNat (nat_lit 999799117276250112)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 693554342615056384)), (Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 693554342615056384)), (Int.ofNat (nat_lit 891712726219358208)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 693554342615056384)), (Int.ofNat (nat_lit 909727124728840192)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 693554342615056384)), (Int.ofNat (nat_lit 927741523238322176)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 693554342615056384)), (Int.ofNat (nat_lit 945755921747804160)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 693554342615056384)), (Int.ofNat (nat_lit 963770320257286144)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 693554342615056384)), (Int.ofNat (nat_lit 981784718766768128)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 693554342615056384)), (Int.ofNat (nat_lit 999799117276250112)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 711568741124538368)), (Int.ofNat (nat_lit 873698327709876224)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 711568741124538368)), (Int.ofNat (nat_lit 891712726219358208)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 711568741124538368)), (Int.ofNat (nat_lit 909727124728840192)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 711568741124538368)), (Int.ofNat (nat_lit 927741523238322176)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 711568741124538368)), (Int.ofNat (nat_lit 945755921747804160)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 711568741124538368)), (Int.ofNat (nat_lit 963770320257286144)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 711568741124538368)), (Int.ofNat (nat_lit 981784718766768128)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)]),
  ([(Int.ofNat (nat_lit 711568741124538368)), (Int.ofNat (nat_lit 999799117276250112)), (Int.ofNat (nat_lit 1152921504606846976))], [(nat_lit 9007199254740992), (nat_lit 9007199254740992), (nat_lit 281474976710656)])]
def PT0 : HTree := (.node 0 (.node 0 (.node 0 (.node 1 (.node 1 (.node 1 (.leaf 0) (.leaf 1)) (.node 1 (.leaf 2) (.leaf 3))) (.node 1 (.node 1 (.leaf 4) (.leaf 5)) (.node 1 (.leaf 6) (.leaf 7)))) (.node 1 (.node 1 (.node 1 (.leaf 8) (.leaf 9)) (.node 1 (.leaf 10) (.leaf 11))) (.node 1 (.node 1 (.leaf 12) (.leaf 13)) (.node 1 (.leaf 14) (.leaf 15))))) (.node 0 (.node 1 (.node 1 (.node 1 (.leaf 16) (.leaf 17)) (.node 1 (.leaf 18) (.leaf 19))) (.node 1 (.node 1 (.leaf 20) (.leaf 21)) (.node 1 (.leaf 22) (.leaf 23)))) (.node 1 (.node 1 (.node 1 (.leaf 24) (.leaf 25)) (.node 1 (.leaf 26) (.leaf 27))) (.node 1 (.node 1 (.leaf 28) (.leaf 29)) (.node 1 (.leaf 30) (.leaf 31)))))) (.node 0 (.node 0 (.node 1 (.node 1 (.node 1 (.leaf 32) (.leaf 33)) (.node 1 (.leaf 34) (.leaf 35))) (.node 1 (.node 1 (.leaf 36) (.leaf 37)) (.node 1 (.leaf 38) (.leaf 39)))) (.node 1 (.node 1 (.node 1 (.leaf 40) (.leaf 41)) (.node 1 (.leaf 42) (.leaf 43))) (.node 1 (.node 1 (.leaf 44) (.leaf 45)) (.node 1 (.leaf 46) (.leaf 47))))) (.node 0 (.node 1 (.node 1 (.node 1 (.leaf 48) (.leaf 49)) (.node 1 (.leaf 50) (.leaf 51))) (.node 1 (.node 1 (.leaf 52) (.leaf 53)) (.node 1 (.leaf 54) (.leaf 55)))) (.node 1 (.node 1 (.node 1 (.leaf 56) (.leaf 57)) (.node 1 (.leaf 58) (.leaf 59))) (.node 1 (.node 1 (.leaf 60) (.leaf 61)) (.node 1 (.leaf 62) (.leaf 63)))))))
theorem tree_ok0 : treeB PB0 PT0 CS HS = true := by decide +kernel
theorem PB_len0 : PB0.length = 64 := by decide +kernel
end PMSLAB.PW_d1_1o2_3o4
#print axioms PMSLAB.PW_d1_1o2_3o4.tree_ok0
