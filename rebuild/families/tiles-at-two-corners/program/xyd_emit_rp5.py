import sys, os
os.environ.setdefault("XYD_KD", "1"); os.environ.setdefault("XYD_PH", "1")
import xyd_emit_c2 as E
from fractions import Fraction as F
C, G, TK, T, Kb = E.C, E.G, E.TK, E.T, E.Kb
KAP = F(17, 16)
class Boxes(E.Boxes):
    def raw(s, box):
        R, p, hx = box; r = T >> hx; D = (r, r, []); o = C.Ops(Kb, D); mul, sq = o.mul, o.sq; one = C.cst(1); P_ = C.add(TK.tk_ofPt(E.pt_of(p)), G.tk_varY()); rr = mul(TK.tk_ofPt(E.pt_of(KAP)), C.add(TK.tk_ofPt(E.pt_of(R)), G.tk_varX())); rp = mul(rr, P_)
        X = C.sub(rp, one); Y = C.sub(X, rr); x2, y2 = sq(X), sq(Y); cd, iD = s.inv(D, C.add(C.add(y2, mul(X, Y)), x2))
        if iD is None: return None
        m2 = mul(mul(mul(C.neg(X), C.sub(one, P_)), C.add(C.sub(one, Y), y2)), iD); m3 = mul(mul(mul(C.neg(Y), P_), C.add(C.sub(one, X), x2)), iD); cS, iS = s.inv(D, C.add(C.add(one, m2), m3))
        if iS is None: return None
        return dict(D=D, a2=X, a3=Y, A2=C.neg(x2), A3=C.neg(y2), w1=iS, w2=mul(m2, iS), w3=mul(m3, iS), mu2=m2, mu3=m3), cd, cS
def outside(box):
    R, p, hx = box; h = F(1, 2 ** hx); lo = max(R - h, 0); return 17 * lo * max(p - h, 0) > 1 or 255 * lo * max(1 - p - h, 0) > 16 or lo >= F(1, 8)
def lemma(box, R0, sw):
    R, p, hx = box; h = F(1, 2 ** hx); return R0 <= T // 4 and ((sw == 0 and 128 * (p - h) >= 125) or 512 * (p + h) <= 11 or 512 * (p - h) >= 505 or (64 * (p - h) >= 63 and 17 * 10 ** 6 * (R + h) * (1 - p + h) <= 16 * 899))
class Search(E.Search):
    def start(s, box): s.R1 = T; s.Wr = 1; H = T // 2; s.sq = [((-H, H), H), ((H, H), H)]; s.S = [s.run(box, z, h) for z, h in s.sq]; s.W = None; s.wq = []
    def run(s, box, z, h, db=0, ds=0):
        if outside(box): s.cnt("s:dom"); return ("dom",)
        return E.Search.run(s, box, z, h, db, ds)
def end_tree(bx, box, sw, R0, db, maxb):
    if outside(box): return ("dom",)
    if lemma(box, R0, sw): return ("lem",)
    q = bx.getD(box, sw); r, why = E.end_leaf(q[0], R0) if q is not None else (None, "base")
    if r: return ("leaf",) + r
    if db >= maxb: return ("FAIL", box, sw, why)
    h = F(1, 2 ** (box[2] + 1)); bs = [(box[0] + a * h, box[1] + c_ * h, box[2] + 1) for a in (-1, 1) for c_ in (-1, 1)]; return ("B", bs, [end_tree(bx, b, sw, R0, db + 1, maxb) for b in bs])
RADII = ((1, 4), (3, 16), (1, 8), (3, 32), (1, 16), (3, 64), (5, 128), (1, 32), (7, 256), (3, 128), (5, 256), (9, 512), (1, 64), (3, 256), (1, 128))
def radius(bx, box, sw, maxb):
    for n, d in RADII:
        try: et = end_tree(bx, box, sw, T * n // d, 0, maxb)
        except ZeroDivisionError: continue
        if not E.has_fail(et): return n, d, et
    return None
