#!/usr/bin/env python3
""
import json, sys, time
AR = sys.argv[:]
import os
os.environ.setdefault("HL_NEW", "1")
sys.path.insert(0, os.environ['R'] + '/pm')
import importlib  # noqa: E402
if os.environ.get('TP_PRE'): importlib.import_module(os.environ['TP_PRE'])      
import ff_server_far_h2_v2 as FF  # noqa: E402  (its helpers iv, kits, nw_text; the module runs nothing on import)
PL, C_, T_, RS, PRG = FF.PL, FF.C_, FF.T_, FF.RS, FF.PRG
import importlib.util  # noqa: E402
sp_ = importlib.util.spec_from_file_location('tp_leaf', os.environ['TP_LEAF']); TP = importlib.util.module_from_spec(sp_); TP.PL = PL; sp_.loader.exec_module(TP)


def co(K, x):
    c, ms = PL.coeffs(K, x); d = 2.0 ** K.S; ix = {m: i for i, m in enumerate(ms)}
    q = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 0, 0), (1, 1, 0), (1, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2)]
    return [c[ix[m]] / d for m in q] + [(x.e + sum(abs(c[i]) for m, i in ix.items() if sum(m) > 2)) / d]


def serve(q):
    W = int(q.get('W', 160)); KM = PL.kit(q['K']); env = PL.models(q['env9']); rec, xb, X0, why = PL.fresh_rec(KM, env, W); rel = lambda x, y: float(max(abs(x[i] - y[i]) / (abs(y[i]) + 1e-300) for i in range(6)))  # noqa: E731
    a = dict(kind=None, why=why, move=rel(xb, X0))
    if q.get('other'):
        Xo = PL.centres(KM, PL.models(q['other'])); a['sep'] = rel(X0, Xo); a['same'] = bool(rel(xb, X0) < rel(xb, Xo))
    if rec is None: return a
    if a.get('same') is False: a['why'] = 'other member'; return a
    PL.HL.NEW = 0; PL.D.setw(W); KR_, _, er = PL.G.root_env(dict(pc=rec['box']['pc'], h=rec['box']['h'], x0=rec['seed']['x0'], y0=rec['seed']['Y0'], rR=rec['radii']['rR'], rI=rec['radii']['rI']), PL.D.KS)
    K5 = PL.D.K; e5 = [PL.T.ccast(KR_, K5, z) for z in er[:9]]
    a['K5'] = [[int(v) for v in K5.L], int(K5.S), repr(K5.OL)]; a['e5'] = [[[int(p.v), int(p.e), int(p.bd)] for p in z] for z in e5]; a['co'] = [[co(K5, p) for p in z] for z in e5]
    LF = TP.leaf(dict(lift=q['lift'], K5=a['K5'], e5=a.pop('e5'), co=a.pop('co'), pc=[int(v) for v in rec['box']['pc']], h=[int(v) for v in rec['box']['h']])); a.pop('K5')
    if not LF.get('kind'): a['why'] = 'tp ' + str(LF.get('why'))[:60]; a['num'] = LF.get('num'); return a
    Ks = FF.kits(W); iv = FF.iv; pc, h = iv(rec['box']['pc']), iv(rec['box']['h']); X, Y = C_.newton(Ks, 3, 6, 8, 4, pc, h, [tuple(iv(v)) for v in rec['seed']['x0']], [[tuple(iv(v)) for v in w] for w in rec['seed']['Y0']], *PRG); need = [0] * 12
    for j in range(6):
        d = T_.csub(Ks[12], T_.ccast(KM, Ks[12], env[3 + j]), T_.ccast(Ks[8], Ks[12], X[j])); need[j], need[6 + j] = T_.mag1(Ks[12], d[0]), T_.mag1(Ks[12], d[1])
    tight = iv(rec['radii']['rR']) + iv(rec['radii']['rI']); w0 = [max(a_ + (a_ >> 20) + 4096, b_) for a_, b_ in zip(need, tight)]
    wd = RS.wide(dict(box=rec['box'], seed=rec['seed'], orders=dict(cdeg=8, ydeg=4, gR=12, gM=7), kit=dict(W=W), chart='factored_mix1', cls='mix1'), w0)
    if not wd['ok']: a['why'] = 'wide ' + str(wd['worst']); a['need'] = need; return a
    tx, ty = FF.nw_text(X, Y, pc, h, [tight, wd['wide']], W)
    a.update(kind='tp', text=LF['text'], num=LF.get('num'), pc=pc, h=h, rR=tight[:6], rI=tight[6:], bR=iv(wd['wide'][:6]), bI=iv(wd['wide'][6:]), nwX=tx, nwY=ty, why=None); return a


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
