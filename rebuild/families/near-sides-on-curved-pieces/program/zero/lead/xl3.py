import xl2
from xl2 import *
def endG(en, E):
    M.E = E; n9 = W(9); return [(FT(n9 * en.s), 0), (FT(n9 * en.r), 1), (FT(n9 * en.f), 2), (FT(en.q), 4)]
FT = L1.FT; DI, reP, wqQ, Dn = L1.DI, L1.reP, L1.wqQ, L1.Dn
def exactG(s, fG, lo, hi, v):
    lq, hq = None if lo is None else (lo[0], lo[1]), (hi[0], hi[1]); _, i, r, q = v[0]; d = DI[i]; ts = [(reP(d, f.m.x.g), f.e, n) for f, n in fG]
    return dict(kd=5, hi=hq, d=[d, (0, 0), (0, 0)], r=r, q=q, wa=0, wb=0) if wqQ(s.X, lq, hq, r, q, ts) else None
_w = inspect.getsource(xl2.walkE); assert _w.count("T_ = (('A', s.tA), ('B', s.tB), ('F', s.tF))") == 1 and _w.count('x = s.exact(nm, lo, hi, v)') == 1
_w = _w.replace('def walkE(', 'def walkG(').replace("T_ = (('A', s.tA), ('B', s.tB), ('F', s.tF))", "fG = endG(en, s.E); tG = lambda lo, hi: (lambda v: (v[0], [v]))(s.fl(lo, hi, [(f, n, None) for f, n in fG])); T_ = (('A', s.tA), ('B', s.tB), ('F', s.tF), ('G', tG))").replace('x = s.exact(nm, lo, hi, v)', "x = exactG(s, fG, lo, hi, v) if nm == 'G' else s.exact(nm, lo, hi, v)")
_l = dict(xl2.__dict__); _l.update(endG=endG, exactG=exactG); exec(_w, _l); walkG = _l['walkG']
_p = inspect.getsource(xl2.pieceE).replace('def pieceE(', 'def pieceG(').replace('walkE(', 'walkG('); _l = dict(xl2.__dict__); _l.update(walkG=walkG); exec(_p, _l); pieceG = _l['pieceG']
