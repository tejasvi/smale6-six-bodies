import sys, os, inspect, math, json, time
CC = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lead'); NB = __import__('near_home').TWIN
os.environ.setdefault('EXTT', '1'); os.environ.setdefault('NOREF', '1')
_av = sys.argv[:]; sys.path.insert(0, CC); sys.argv = ['x']
import xl3 as X3, sgn as SG
import xl2 as X2, xlean as XL, c0_lean1 as L1, refx as RX, endw as EW
import genx2
GENX = genx2
for k in [k for k, v in list(sys.modules.items()) if str(getattr(v, '__file__', '')).startswith(CC)]: del sys.modules[k]
sys.path[:] = [p for p in sys.path if not p.startswith(CC)]
import types; _m2 = types.ModuleType('curv2'); _m2.__file__ = NB + 'CURV2.py'; sys.modules['curv2'] = _m2; G2 = _m2.__dict__; sys.argv = ['x']; exec(compile(open(NB + 'CURV2.py').read(), NB + 'CURV2.py', 'exec'), G2); sys.argv = _av
M1, MQ1, XG1, KT1, W1, inv1 = XL.M, XL.MQ, XL.XG, XL.KT, XL.W, XL.inv
EN1, two30, Fr = XL.EN, XL.two30, XL.Fr
_src = inspect.getsource(L1.own1); _t = _src[_src.index('it = M(KT.IQ) * td;'):]; assert _t.count("R = P2 * inv(Cq); own1.O = O") == 1
_t = 'def own3(O, U, Cd, td, E, sd, ref):\n    M.E = E; one = W(1)\n    ' + _t.replace("R = P2 * inv(Cq); own1.O = O", "R = P2 * inv(Cq); O = refIx(O, O[0] * O[0], (O[0] * O[0]) * inv(R * R), inv(U), Cd * inv(U), ref) if ref else O; own3.O = O")
_l = dict(L1.__dict__); _l['refIx'] = RX.refIx; exec(_t, _l); own3 = _l['own3']
cv = lambda g: XG1.GQ(getattr(g, 'o', 0), [int(x) for x in g.a], [int(x) for x in g.b], int(g.r))
def nIN(pc, m, sd):

    L = pc.member(m); l3, h3 = pc.l3, pc.h3; cG = XG1.cst(0, (l3 + h3) << 29, 0, (h3 - l3) << 29); Eb = pc.E; E = KT1.EV((Eb.l[0], Eb.l[1], l3), (Eb.h[0], Eb.h[1], h3), cv(Eb.F1), cv(Eb.F2), XG1.mul(cG, cG), cG); M1.E = E
    F = {k: M1(MQ1((0, 0, 0), cv(v.x.g))) for k, v in L.items()}; mono = lambda *e: M1(MQ1(e, XG1.gint(1))); one = W1(1); td = mono(0, 0, 3); it = M1(KT1.IQ) * td; Pl, Mi = one + it, one - it; Uq, Cq = mono(2, 2, 0), mono(0, 1, 0)
    iAl = inv1(F['al']); o0 = mono(1, 1, 0) * iAl; o1 = mono(0, -1, 0) * inv1(F['al'] * (F['ph'] * F['ep'])); P2 = Pl * (Uq * o0) + Mi; o2 = -((P2 * inv1(Cq * Mi)) * inv1(Cq * F['ep'])); o3 = (mono(1, 1, 0) * F['ya']) * iAl; o5 = (mono(1, 0, 0) * F['yb']) * inv1(F['al'] * F['ep'])
    return dict(O=[o0, o1, o2, o3, F['yd'], o5], U=Uq, Cd=Cq, td=td, E=E, sd=sd)
def small(I):

    E = I['E']; hi = lambda e: math.prod(Fr(E.h[q], two30) ** e[q] for q in range(3)); Xu = (lambda: (setattr(M1, 'E', E), I['U'] * I['O'][0])[1])(); return min(Xu.x.e) >= 0 and hi((0, 0, 3)) <= Fr(1, 8) and hi(Xu.x.e) * XL.upA(Xu) <= Fr(1, 8)
def okI(I):

    own3(I['O'], I['U'], I['Cd'], I['td'], I['E'], I['sd'], 0); return XL.L1.mok(I['O'][2].x) if hasattr(XL.L1, 'mok') else True
FAILS = (EN1.Fail, AssertionError, XL.No, ZeroDivisionError, OverflowError)
def own_(I, ref): return own3(I['O'], I['U'], I['Cd'], I['td'], I['E'], I['sd'], ref)
def tD(I):

    z = 9.
    for ref, kd in ((0, 'D'), (3, 'R')):
        try: X, U, O0, Cd, td, E, r2, r3, R5, Jm = own_(I, ref); q = L1.chainL(X, O0, Cd, td, E, r2, r3)
        except FAILS: continue
        if q['ok']: return kd, q['k'], q['rr']
        z = min(z, q['rr'])
    return None, None, z
_FA = inspect.getsource(X3.pieceG if hasattr(X3, 'pieceG') and False else X2.pieceE)
_FA = _FA.replace('def pieceE(st, e, B, r, kind, KM=8., ref=3, net=None):', 'def pE(I, kind, KM=8., ref=3):').replace('try: own1(st, e, B, r); own = own2(st, e, B, r, ref)', "try: own_(I, 0); own = own_(I, ref)"); assert 'st, e' not in _FA
_l = dict(X2.__dict__); _l['own_'] = own_; exec(_FA, _l); pE = _l['pE']
_FX = inspect.getsource(XL.pieceX1); _FX = _FX.replace('def pieceX1(st, e, B, r, KM=8., k4=(3, 4, 5, 6, 8, 11, 16, 24, 40, 80, 200), win=True, ref=3):', 'def pX(I, KM=8., k4=(3, 4, 5, 6, 8, 11, 16, 24, 40, 80, 200), win=True, ref=3):').replace('try: own1(st, e, B, r); Ow = own1.O; own = own2(st, e, B, r, ref)', "try: own_(I, 0); own = own_(I, ref)").replace('ph = Fr(E.hiN(*e[0]), two30)', 'ph = Fr(E.h[0], two30)').replace('energyX(E, own2.O, U, Cd, td, st[4], st[5],', "energyX(E, own3.O, U, Cd, td, I['sd'], 'mix2',"); assert 'st,' not in _FX and 'st[' not in _FX, _FX[:600]
_l = dict(XL.__dict__); _l.update(own_=own_, own3=own3); exec(_FX, _l); pX = _l['pX']
def load(tube, side, phi=None): G2['init'](tube); G2['SIDE_'][0] = side; return G2['load_regs'](phi)
def piece(P, reg=0): G2['CUR'][0] = reg; return G2['NS']['Piece'](G2['TB'], list(P), True)
if __name__ == '__main__':
    tube, side = sys.argv[1:3]; phi = sys.argv[3] if len(sys.argv) > 3 and sys.argv[3] != '-' else None; print('regions', load(tube, side, phi), [(str(a), str(b)) for a, b, _ in G2['REGS']]); box = G2['TB']['box']; print('box', [(c / 2 ** 64, h / 2 ** 64) for c, h in box]); sd = side == 'B'
    C0 = Fr(sys.argv[4]) if len(sys.argv) > 4 else Fr(0)
    for wz, wc in ((Fr(1, 64), Fr(1, 32)), (Fr(1, 32), Fr(1, 16)), (Fr(1, 16), Fr(1, 8))):
        for lv in (0, 2, 4, 6, 8, 10, 12, 16, 20):
            ht = Fr(1, 2 ** lv); P = (Fr(0), C0, -1 + ht, wz, wc, ht); out = []
            for m in (False, True):
                try: pc = piece(P); I = nIN(pc, m, sd); s = small(I); okI(I)
                except (G2['EN'].Fail,) + FAILS as e: out.append('m%d block %s' % (m, e)); continue
                d = tD(I); t0 = time.time(); x = pE(I, 'X') if not d[0] else None; y = pX(I) if x and not x['ok'] else None; u = ((I['E'].l[0] + I['E'].h[0]) * (I['E'].l[1] + I['E'].h[1]) / 4 / two30 ** 2) ** 2
                out.append('m%d small %s D %s %.3g' % (m, s, d[0], d[2]) + (' E %s %s' % (x['ok'], x['why'][:40]) if x else '') + (' X %s %s' % (y['ok'], str(y['why'])[:40]) if y else ''))
            print('wz 1/%d wc 1/%d t 2^-%d T1 %.2g' % (1 / wz, 1 / wc, lv, (I['E'].h[2] / two30) ** 3 / u), ' | '.join(out), flush=True)
