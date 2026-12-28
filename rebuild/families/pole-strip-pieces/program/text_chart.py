"""Common lines of the Lean texts."""
import json
import os
import sys
sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
import twin_numbers as MT
from text_parts import ins_lean, pairs_lean, monos_lean
HDR = ['set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '']
OPEN = 'open MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.KG MixHoTM.Chk MixHoTM.Kill MixTM5 MixTMS MixTMKitsW192 PK2'

def write_new(p, text):
    if os.path.exists(p):
        if open(p).read() != text:
            raise SystemExit('REFUSED: %s exists with different content' % p)
        print('kept (identical)', p)
        return
    open(p, 'x').write(text)
    print('wrote', p, os.path.getsize(p))
