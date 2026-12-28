#!/usr/bin/env python3
""
import json, sys, time
AR = sys.argv[:]
import os
os.environ.setdefault("HL_NEW", "1")
import pm_leafserver_v2 as PL  # noqa: E402
import fast_on; fast_on.on(PL)  
import os as _os, sys as _s; _s.path.insert(0, _os.path.dirname(_os.path.abspath(__file__))); import mixtm4_fast_v3 as _MF; _MF.install()
sys.argv = AR
RS = PL.RS; T_, C_, PRG = RS.T_, RS.C_, RS.PRG['RowsFM1']; KS, PLC = {}, {}
DG = {D: [d for d in range(D + 1) for _ in range((d + 1) * (d + 2) // 2)] for D in (8, 4)}
def kits(W):
    if W not in KS: KS[W] = [T_.mk_kit(g, 64, W) for g in range(13)]
    return KS[W]
def places(K):
    if (K.L.D, K.L.w) not in PLC: PLC[K.L.D, K.L.w] = [K.L.w * T_.pexp(K.L, m) for m in T_.monos(K.L.D)]
    return PLC[K.L.D, K.L.w]
def coefs(K, v):
    w, pl, c = K.L.w, places(K), []; o = sum(1 << (p + w - 1) for p in pl); n = v + o
    for p in pl: c.append(((n >> p) & ((1 << w) - 1)) - (1 << (w - 1)))
    assert sum(a << p for a, p in zip(c, pl)) == v, 'slots'
    return c
def pack(cs, D):
    w = [max([abs(c[i]) for c in cs for i in range(len(c)) if DG[D][i] == d] + [1]).bit_length() + 1 for d in range(D + 1)]; n = at = 0
    for c in cs:
        for i, a in enumerate(c):
            k = w[DG[D][i]]; assert -(1 << (k - 1)) <= a < (1 << (k - 1)); n |= (a + (1 << (k - 1))) << at; at += k
    return w, n
def nw_text(X, Y, pc, h, radsets, W):
    """k1_emit_sw3.nw_text with the preconditioner tested by checkCore for EVERY radius set (tight and wide)"""
    Ks = kits(W); sf, K8, K4, PMc = '' if W == 192 else 'a', Ks[8], Ks[4], type(X[0][0]); rad = [max(a, b) for a, b in zip(radsets[0][:6], radsets[0][6:])]
    w, n = pack([coefs(K8, int(p.v)) for z in X for p in z], 8); tx, pl = '(SWXC.V2.cX %d SWXC.V2.pl8%s %s %d)' % (len(X), sf, w, n), places(K4)
    for m in (36, 44, 0):
        o, R, mx = [], [], max(rad)
        for z, rd in zip(Y, rad):
            t = max(0, 64 - m - max(0, (mx // max(1, rd)).bit_length())) if m else 0
            q = [[(a + (1 << t >> 1)) >> t for a in coefs(K4, int(p.v))] for y in z for p in y]; o.append((t, q)); v = [PMc(sum((a << t) << p for a, p in zip(c, pl)), 0, 0) for c in q]; R.append([(v[2 * i], v[2 * i + 1]) for i in range(len(v) // 2)])
        if not m or all(C_.checkCore(Ks[12], Ks[7], K8, K4, 3, 6, PRG[0], PRG[1], pc, h, r[:6], r[6:], X, R) for r in radsets): break
    return tx, '(SWXC.V2.cY %d SWXC.V2.pl4%s [%s])' % (len(o), sf, ', '.join('(%d, %s, %d)' % ((t,) + pack(q, 4)) for t, q in o))
iv = lambda v: [int(x) for x in v]  # noqa: E731
def serve(q):
    W = int(q.get('W', 160)); KM = PL.kit(q['K']); env = PL.models(q['env9']); rec, xb, X0, why = PL.fresh_rec(KM, env, W); rel = lambda x, y: float(max(abs(x[i] - y[i]) / (abs(y[i]) + 1e-300) for i in range(6)))  # noqa: E731
    a = dict(kind=None, why=why, move=rel(xb, X0))
    if q.get('other'):
        Xo = PL.centres(KM, PL.models(q['other'])); a['sep'] = rel(X0, Xo); a['same'] = bool(rel(xb, X0) < rel(xb, Xo))
    if rec is None: return a
    if a.get('same') is False: a['why'] = 'other member'; return a
    PL.HL.NEW = 0; PL.D.setw(W); KR_, _, er = PL.G.root_env(dict(pc=rec['box']['pc'], h=rec['box']['h'], x0=rec['seed']['x0'], y0=rec['seed']['Y0'], rR=rec['radii']['rR'], rI=rec['radii']['rI']), PL.D.KS); L, wh = None, []
    for sw in ([True, False] if q.get('first') == 'x' else [False, True]):
        k_, t_ = PL.leafD(KR_, None, er[:9], q['lift'], W, sw)
        if k_ == 'dz' or k_ == 'a' and not sw: L = dict(kind='d23' if sw else 'df', text=t_); break
        wh.append(('x:' if sw else 'p:') + str(t_ if not k_ else k_)[:24])
    if L is None: a['why'] = 'far ' + ' '.join(wh); return a
    Ks = kits(W); pc, h = iv(rec['box']['pc']), iv(rec['box']['h']); X, Y = C_.newton(Ks, 3, 6, 8, 4, pc, h, [tuple(iv(v)) for v in rec['seed']['x0']], [[tuple(iv(v)) for v in w] for w in rec['seed']['Y0']], *PRG); need = [0] * 12
    for j in range(6):
        d = T_.csub(Ks[12], T_.ccast(KM, Ks[12], env[3 + j]), T_.ccast(Ks[8], Ks[12], X[j])); need[j], need[6 + j] = T_.mag1(Ks[12], d[0]), T_.mag1(Ks[12], d[1])
    tight = iv(rec['radii']['rR']) + iv(rec['radii']['rI']); w0 = [max(a_ + (a_ >> 20) + 4096, b_) for a_, b_ in zip(need, tight)]
    wd = RS.wide(dict(box=rec['box'], seed=rec['seed'], orders=dict(cdeg=8, ydeg=4, gR=12, gM=7), kit=dict(W=W), chart='factored_mix1', cls='mix1'), w0)
    if not wd['ok']: a['why'] = 'wide ' + str(wd['worst']); a['need'] = need; return a
    tx, ty = nw_text(X, Y, pc, h, [tight, wd['wide']], W)
    a.update(kind=L['kind'], text=L['text'], pc=pc, h=h, rR=tight[:6], rI=tight[6:], bR=iv(wd['wide'][:6]), bI=iv(wd['wide'][6:]), nwX=tx, nwY=ty, why=None); return a
if __name__ == '__main__':
    PL._out.write(json.dumps(dict(ready=1)) + '\n'); PL._out.flush()
    for ln in PL._stdin:
        if not ln.strip(): continue
        t0 = time.process_time()
        try:
            q = json.loads(ln)
            if q.get('op') == 'quit': break
            a = serve(q)
        except Exception as ex:  # noqa: BLE001
            import traceback; a = dict(kind=None, why='error %s %s' % (type(ex).__name__, str(ex)[:300]), tb=traceback.format_exc()[-1200:])
        a['cpu'] = round(time.process_time() - t0, 2); PL._out.write(json.dumps(a) + '\n'); PL._out.flush()
