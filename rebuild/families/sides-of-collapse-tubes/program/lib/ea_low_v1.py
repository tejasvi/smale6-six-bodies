import sys, os, copy; sys.dont_write_bytecode = True; sys.path[:0] = [os.path.dirname(os.path.abspath(__file__))]
import ea_side_v1 as E, ea_half_v1 as EH
from ea_side_v1 import MT, XT, WD, digs, word, monos
KITS = {8: (E.KR, E.IR, E.OR)}; NOW = [8]; MODS = []
def kit(D):
    if D not in KITS: K = MT.mk_kit(D, 64, 192); I = XT.MixI(K); KITS[D] = (K, I, XT.XOpsG(I, 0))
    return KITS[D]
def use(D):
    if NOW[0] == D: return
    K, I, O = kit(D); E.KR, E.IR, E.OR = K, I, O; NOW[0] = D
    for m in MODS:
        if hasattr(m, 'KR'): m.KR = K
        if hasattr(m, 'IR'): m.IR = I
def low(Pc, D):

    P = copy.copy(Pc); P.TS = monos(D); n = len(P.TS); P.cen, P.rad = [], list(Pc.rad); assert Pc.TS[:n] == P.TS and Pc.DC >= D
    for l in range(6):
        w = []
        for q in (0, 1): d = digs(Pc.cen[l][0][q], len(Pc.TS)); w.append(word(d[:n])); P.rad[l + 6 * q] += sum(abs(x) for x in d[n:])
        P.cen.append([tuple(w)])
    P.DC = D; P.kit = 'K%d' % D; P.big = Pc; return P
