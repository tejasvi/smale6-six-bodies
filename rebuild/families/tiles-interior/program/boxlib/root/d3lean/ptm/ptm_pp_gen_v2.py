#!/usr/bin/env python3

import ptm_pp_gen_v1 as G1
import ptm_diff_v1 as DF
from ptm_pp_gen_v1 import (S, M1C, M2C, rows, qu_row, newton, torus, taylor, poly_eval, to_model,
                           krawczyk_radii, tube_check_models)

class System(G1.System):
    def __init__(self, ONE, nf, builder_fn):
        super().__init__(ONE, nf, builder_fn)
        self.Jprog_dsl, self.Jo_dsl = self.Jprog, self.Jo
        out, ents = DF.diffp(ONE, nf, self.Fprog)
        self.Jprog = out
        self.Jo = DF.jac_out(ents, self.Fo, nf)
        self.nf = nf

def lean_chart(E, key, sm, nb):

    nf = sm.nf
    return ('def FP_%s : List PTM.Node := %s\ndef FO_%s : List Nat := %s\n'
            'def JP_%s : List PTM.Node := %s\ndef JO_%s : List (List Nat) := %s\n'
            'theorem JP_%s_eq : (PTM.diffP (Int.ofNat LAY.ONE) %d FP_%s).1 = JP_%s := by decide +kernel\n'
            'theorem JO_%s_eq : PTM.jacOut (PTM.diffP (Int.ofNat LAY.ONE) %d FP_%s).2 FO_%s %d = JO_%s := by '
            'decide +kernel\n'
            'theorem FP_%s_wf : PTM.progWFb %d FP_%s = true := by decide +kernel\n'
            'theorem FO_%s_in : PTM.outsInb FO_%s FP_%s = true := by decide +kernel\n'
            % (key, E.prog(sm.Fprog), key, sm.Fo, key, E.prog(sm.Jprog), key, sm.Jo,
               key, nf, key, key, key, nf, key, key, nf, key, key, nb, key, key, key, key))

def lean_tubeT(nm, key, nf, cen, rad, Y, pins, base_thm):

    return ('theorem %s : PTM.tubeCheck LAY FP_%s FO_%s (PTM.diffP (Int.ofNat LAY.ONE) %s.length FP_%s).1 '
            '(PTM.jacOut (PTM.diffP (Int.ofNat LAY.ONE) %s.length FP_%s).2 FO_%s %s.length) %s %s %s %s [] = true := by\n'
            '  rw [show %s.length = %d from rfl, JP_%s_eq, JO_%s_eq]\n  exact %s\n'
            % (nm, key, key, cen, key, cen, key, key, cen, cen, rad, Y, pins, cen, nf, key, key, base_thm))
