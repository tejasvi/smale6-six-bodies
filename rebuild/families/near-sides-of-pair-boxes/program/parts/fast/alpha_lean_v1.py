0
_XG = NS['XG']; _D = 1 << 60; _HALF = _XG.cst(0, _D // 2, 0, 0); _S1 = _XG.SB(1 << 30, 1 << 30)
def _isqC(a, b):
    r = _XG.root(_XG.nsq(a, b)); x = _XG.root(max(r + a, 0) // 2 * _D); y = _XG.root(max(r - a, 0) // 2 * _D); return _XG.cst(0, x, -y if b < 0 else y, 0)
def _nwt(w, r): return _XG.mul(_XG.addE(r, _XG.mul(w, _XG.inv(r))), _HALF)
def _csqF(w):
    c = _nwt(w, _nwt(w, _nwt(w, _isqC(w.a[0], w.b[0])))); c = _XG.GQ(0, c.a, c.b, 0); e = _XG.addE(w, _XG.neg(_XG.mul(c, c))); l = c.a[0] - c.linL() - c.linQ()
    if w.o != 0 or l <= 0: raise EN.Fail('root form of the label')
    return _XG.GQ(0, c.a, c.b, (e.U() + e.r) * _D // l + 1)
_alpha0 = TT.alpha
def _alpha(th, ze, sa):
    zf = W(1) if abs(ze - 1) < 1e-9 else M(MQ((0, 0, 0), TT.gq(ze, 1e-17))); th2 = th * th; w = (W(1) + th2) * (zf + th2)
    if tuple(w.x.e) != (0, 0, 0): raise EN.Fail('label root exponents %s' % (w.x.e,))
    g = _csqF(w.x.g); s0 = cmath.sqrt(ze)
    if (complex(g.a[0], g.b[0]) * s0.conjugate()).real < 0: g = _XG.neg(g)
    v = M(MQ((0, 0, 0), g)); return (v if sa > 0 else -v) * inv(th)
TT.alpha = _alpha
if hasattr(N, 'TT'): N.TT.alpha = _alpha
