import os, json, time
import numpy as np
ON = os.environ.get('OLDPRE', '1') == '1'; LOG = open(os.environ['OLDLOG'], 'a') if os.environ.get('OLDLOG') else None; ST = dict(n=0, cut=0)
def install(D, E, FB=None):
    Z, SZ, EL, M125 = D.Z, D.SZ, D.EL, D.M125; core0 = D.Box.core; CD = {}
    if getattr(D.Box, '_pre_old', False): return
    def pretest(s, js):
        sgn = s.sgn; v = {i: SZ.cen(D.K, z) for i, z in enumerate(s.e14)}; EL.run_pt(SZ.steps(sgn)[:21], v); fm = Z.P4.choose({n: v[i] for i, n in enumerate(Z.P4.C0 + Z.P4.BASE)}); pg = Z.prog(sgn, fm + s.md, (0, 0) if s.md[0] else (D.KX[D._W[0]],) * 2)
        k = (id(Z.P4), id(pg))
        if k not in CD: CD[k] = E._code(list(pg.st))
        r = {i: M125 @ D.poly(z)[0] for i, z in enumerate(s.e14)}
        with np.errstate(all='ignore'):
            CD[k](r); a = lambda q: r[q] if isinstance(r[q], np.ndarray) else np.full(125, complex(r[q])); om = a(pg.OM).real; ex = {n: a(pg.ix[n]) for n in ('HT', 'm5h', 'ell', 'em')}
            for j, sg, d in pg.RWS:
                if j not in js: continue
                w = {n: a(q) * (sg if n in ('a3', 'K1') else 1) for n, q in d.items()}; w['m5'] = a(pg.M5); w['op'] = a(pg.OP); w.update(ex); q = D.fit(j, w, s.bx, om)
                if q is None or q[1] is None:
                    sh = np.zeros(3)
                    for n in ('X1', 'X2', 'K2', 'H0', 'K1'): z = w[n]; t = np.array([abs(z[112] - z[12]), abs(z[72] - z[52]), abs(z[64] - z[60])]) / 2 / (abs(z[62]) + 1e-300); t = np.nan_to_num(np.minimum(t, 20.), nan=20.); sh += t / (t.sum() + 1e-300)
                    return False, dict(fm=fm, pg=pg, open=[(j, sg, None if q is None else round(float(q[2]), 3))], why='pre fit (%d,%+d)' % (j, sg), share=sh / (sh.sum() + 1e-300), sc=39., wd=2., rows={}, vv={})
        return True, None
    def core1(s, js, again):
        if again or type(s) is not D.Box or getattr(s, 'flipd', False) or not (ON or LOG): return core0(s, js, again)
        t0 = time.time()
        try: ok, f = pretest(s, js)
        except Exception as ex: ok, f = True, type(ex).__name__ + ' ' + str(ex)[:80]
        t1 = time.time(); ST['n'] += 1
        if LOG:
            core0(s, js, again); LOG.write(json.dumps(dict(kind=s.kind, why=s.why[:40], pre=ok, note=f if isinstance(f, str) else None, tpre=round(t1 - t0, 4), tex=round(time.time() - t1, 4))) + '\n'); LOG.flush(); return
        if not ok: ST['cut'] += 1; s.__dict__.update(f); return
        if FB is not None and not FB.old_wanted(): s.__dict__.update(pg=None, open=[], why='pre skip', share=None, sc=39., wd=2., rows={}, vv={}); return
        core0(s, js, again)
        if FB is not None: FB.ST['oldrun'] += 1; FB.ST['oldok'] += s.kind is not None
    D.Box.core = core1; D.Box._pre_old = True
