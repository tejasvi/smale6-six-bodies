"""the exact twin of the positivity test, its environment made once for a certificate, and the even and odd part of an expression at the two members of a pair"""
import sys
sys.dont_write_bytecode = True; sys.set_int_max_str_digits(0)
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import pair_lib_v1 as PL, pk2_exact_v1 as X, pk2_xg_twin_v2 as XT, pk2_mixtm5_twin_v1 as MT, pk2_gen_v7 as G
N = 8


def tup(t): return tuple(t)


class Twin:   # the exact twin of the positivity test (nz_dc_v1.py, single-solution frame), environment once per certificate
    def __init__(s, C):
        s.C = C; assert C.get('params') == 'ppoly' and C.get('builder') == 'XGSingleV1.buildProg1'; s.N = n = C['N']; s.S, WD = C['SDATA'], C['wd']; s.KR = KR = MT.mk_kit(C['LR'], s.S, 192); s.IR = XT.MixI(KR); s.OR = XT.XOpsG(s.IR, 10); ts6 = MT.monos(C.get('DC', 6)); tsL = MT.monos(C['DY'])
        st = lambda k: [[(int(a), int(b)) for a, b in q] for q in C[k]]; pcs = [[(tuple(t), int(c)) for t, c in cs] for cs in C['pcs']]; radN = C['radN']; cen = st('cen_st'); cenR = [XT.gdataX(KR, WD, ts6, cen[l]) for l in range(n)]
        s.env = [XT.gparX(KR, cs) for cs in pcs] + [XT.gdataX(KR, WD, ts6, q) for q in st('par_st')] + [XT.gdataX(KR, WD, tsL, q) for q in st('lam_st')] + [XT.gwiden(cenR[l], radN[l] + radN[n + l]) for l in range(n)]

    def run(s, body, outs):
        n = s.N; inp = lambda a: 2 * n + 3 + a if a < n else a - n; Q = G.varsP(2 * n + 3) + [('add', 3 + j, n + 3 + j) for j in range(n)] + [G.relocIns(n + 3, 3 * n + 3, inp, t) for t in body]; regs = X.tvalues(s.OR, s.env, Q); cs = []
        for o in outs: m = X.tget(s.OR, regs, G.rmap(n + 3, 3 * n + 3, inp, o)); a, b = (MT.c0(s.KR, m.cs[0][0]), MT.c0(s.KR, m.cs[0][1])) if m.cs else (0, 0); d = XT.gsub(s.IR, m, XT.gcstD(s.IR, a, b, s.S)); cs.append([int(a), int(b), s.S, int(XT.gmagN(s.IR, d))])
        return cs


def sym_base(J, nz, outs):   # = FLT.Sym.symBase / symReg
    pb = [tup(t) for t in PL.pair_body(N, J, nz)]; st = PL.pair_t(N, J, nz)[1]; n = 2 * N + 3 + len(pb); rD = 2 * N - 1; I, O = [], []
    for o in outs:
        e, x1 = st[o]
        if x1 is None: I.append(('cst', 0, 0)); O.append((e, n)); n += 1
        else: I += [('mul', x1, x1), ('mul', rD, n)]; O.append((e, n + 1)); n += 2
    return pb + I, O
