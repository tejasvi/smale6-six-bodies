import sys, os, math, importlib.util
import numpy as np

def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    saved = sys.argv
    sys.argv = ['x']
    spec.loader.exec_module(m)
    sys.argv = saved
    return m

te = _load('te3', __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'taylor_eng_v3.py'))
tp = _load('tp2', __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'taylor_pair_v2.py'))
_record_check_v3 = te.record_check

def _record_check_stable(R, y, A, Y, DY=None, Z=None):

    out = _record_check_v3(R, y, A, Y, DY, Z)
    if out.get('ok'):
        disc = (1 - out['kap0']) ** 2 - 8 * out['ynorm'] * out['delta']
        sq = math.sqrt(disc)
        out['rlo'] = 2 * out['delta'] / ((1 - out['kap0']) + sq)
        out['rhi'] = ((1 - out['kap0']) + sq) / (4 * out['ynorm'])
    return out

te.record_check = _record_check_stable
RMIN = 1e-12
SC = 2 ** 80
RFAC = float(os.environ.get('TE_RFAC', '4'))
RFAC_ESC = float(os.environ['TE_RFAC_ESC']) if os.environ.get('TE_RFAC_ESC') else None
NORKILL = os.environ.get('TE_NORKILL') == '1'
NG = 9
KMAX = 3

def g_grid(R, y, rc, h, n=NG):

    D = R.D
    rho = []
    for t in range(3):
        P = np.zeros(R.n, dtype=complex)
        P[0] = rc[t]
        P[R.var[t]] = h[t]
        rho.append(P)
    yj = [(y[0][j], 0.0) for j in range(4)]
    cube = lambda v: R.mul(v, R.mul(v, v, D), D)
    g = cube(yj[0])[0]
    for t in range(3):
        g = g + R.mul((rho[t], 0.0), cube(yj[t + 1]), D)[0]
    us = np.linspace(-1.0, 1.0, n)
    pw = np.array([us ** e for e in range(D + 1)])
    val = np.zeros((n, n, n), dtype=complex)
    for idx, (i, j, k) in enumerate(R.mon):
        if g[idx] != 0:
            val += g[idx] * pw[i][:, None, None] * pw[j][None, :, None] * pw[k][None, None, :]
    return val

def genuine_zero(val):
    a = np.abs(val)
    if np.max(np.abs(val.imag)) <= 1e-9 * np.max(a):
        re = val.real
        return bool(re.min() <= 0.0 <= re.max())
    if a.min() == 0.0:
        return True
    ang = np.angle(val)
    c = [ang[i0:i0 + val.shape[0] - 1, i1:i1 + val.shape[1] - 1, i2:i2 + val.shape[2] - 1]
         for i0 in (0, 1) for i1 in (0, 1) for i2 in (0, 1)]
    A = np.sort(np.stack([x.reshape(-1) for x in c], axis=1), axis=1)
    gaps = np.diff(A, axis=1)
    wrap = A[:, 0] + 2 * np.pi - A[:, -1]
    mg = np.maximum(gaps.max(axis=1), wrap)
    return bool(np.any(mg <= np.pi + 1e-9))

def u_flag(R, y, r):

    DK = min(R.D, te.TRUNC['DK'])
    lo = np.zeros(4)
    hi = np.zeros(4)
    for j in range(4):
        xj = (y[0][j], y[1][j] + r)
        xc = (np.conj(y[0][j]), y[1][j] + r)
        sj = R.mul(xj, xc, DK)
        lo[j] = sj[0][0].real - te.tnc(sj)
        hi[j] = te.l1(sj[0][0]) + te.tnc(sj)
    return bool(all(lo[i] > 0 and hi[j] ** 3 < 256 * lo[i] ** 3 for i in range(4) for j in range(4) if i != j))

def class_check(cname, pc, h_int, D, DY, want_records=False, allow_escL=False, emax=4, allow_escP=False, allow_escK=False):
    R = te.ring(D)
    rc = [pc[t] / SC for t in range(3)]
    h = [h_int[t] / SC for t in range(3)]
    S = te.solve(cname, pc)
    a, b = complex(S['a']), complex(S['b'])
    sols = S['sols']
    if len(sols) != S['want']:
        return dict(ok=False, pair=False, why=['nsol'])
    recs = []
    for y0 in sols:
        y, A, J0i = te.expand_solution(R, y0, rc, h, a, b)
        Y = te.precond(R, y, A, J0i, DY)
        kc = te.record_check(R, y, A, Y, DY, None)
        rec = dict(y0=[complex(v) for v in y0], y=y, Y=Y, kc=kc, r=None, good=False, why='kraw', kill=None)
        if kc['ok']:
            r = min(RFAC * kc['rlo'], math.sqrt(kc['rlo'] * kc['rhi']))
            if r < RMIN < kc['rhi']:
                r = RMIN
            kk = te.kills(R, y, rc, h, r)
            rec['r'] = r
            rec['uk'] = u_flag(R, y, r)
            if not kk['nz']:
                rec['why'] = 'nz'
            elif kk['gkill']:
                rec['good'], rec['why'], rec['kill'] = True, '', 'g'
            elif kk['rkill'] is not None and not NORKILL:
                rec['good'], rec['why'], rec['kill'] = True, '', ('r',) + tuple(kk['rkill'])
            else:
                rec['why'] = 'kill'
                if RFAC_ESC is not None and RFAC_ESC < RFAC:
                    r2 = max(min(RFAC_ESC * kc['rlo'], math.sqrt(kc['rlo'] * kc['rhi'])), min(RMIN, kc['rhi']))
                    rec['r'] = r2
                    rec['uk'] = u_flag(R, y, r2)
        recs.append(rec)
    n = len(recs)
    bad = set(k for k in range(n) if not recs[k]['good'])
    for i1 in range(n):
        for i2 in range(i1 + 1, n):
            if i1 in bad or i2 in bad:
                continue
            if not te.tm_disjoint(R, recs[i1]['y'], recs[i1]['r'], recs[i2]['y'], recs[i2]['r']):
                bad.add(i1)
                bad.add(i2)
    allg = all(r['kill'] == 'g' for r in recs if r['good'])

    def b3(regs, extra=None):

        fail = [x for x in regs if not (x['kill'] == 'g' or x.get('uk'))]
        if extra is not None and not extra.get('uk'):
            fail.append(extra)
        if not fail:
            return True, False
        return False, (len(fail) == 1 and genuine_zero(g_grid(R, fail[0]['y'], rc, h)))

    if not bad:
        out = dict(ok=True, pair=False, why=[], allg=allg)
        out['b3good'], out['b3esc'] = b3(recs)
        if want_records:
            out['recs'] = recs
        return out
    why = sorted(set(recs[k]['why'] or 'disj' for k in bad))
    if len(bad) == 1:
        (ke,) = tuple(bad)
        re_ = recs[ke]
        if re_['why'] == 'kill' and re_['r'] is not None:

            dj = all(te.tm_disjoint(R, re_['y'], re_['r'], recs[k]['y'], recs[k]['r']) for k in range(n) if k != ke)
            if dj:
                escg = genuine_zero(g_grid(R, re_['y'], rc, h))
                out = dict(ok=False, pair=False, esc=True, escg=escg, escidx=ke, why=['kill'], nfail=1, allg=allg)
                out['b3good'], out['b3esc'] = b3([recs[k] for k in range(n) if k != ke], re_)
                if want_records:
                    out['recs'] = [recs[k] for k in range(n) if k != ke]
                    out['escrec'] = re_
                return out

    if allow_escL and 2 <= len(bad) <= emax and all(recs[k]['why'] == 'kill' and recs[k]['r'] is not None for k in bad):
        dj = all(te.tm_disjoint(R, recs[k]['y'], recs[k]['r'], recs[l]['y'], recs[l]['r']) for k in bad for l in range(n) if l != k)
        if dj:
            ks = sorted(bad)
            escgs = [genuine_zero(g_grid(R, recs[k]['y'], rc, h)) for k in ks]
            out = dict(ok=False, pair=False, esc=True, escL=True, escidxs=ks, escgs=escgs, escg=all(escgs), why=['kill'],
                       nfail=len(ks), allg=allg, b3good=False, b3esc=False)
            if want_records:
                out['recs'] = [recs[k] for k in range(n) if k not in bad]
                out['escrecs'] = [recs[k] for k in ks]
            return out

    if allow_escP:
        kb = sorted(k for k in bad if not (recs[k]['why'] == 'kill' and recs[k]['r'] is not None))
        eb = sorted(k for k in bad if recs[k]['why'] == 'kill' and recs[k]['r'] is not None)
        if kb and len(kb) % 2 == 0 and len(kb) <= 2 * KMAX and len(eb) <= emax:
            okE = all(te.tm_disjoint(R, recs[k]['y'], recs[k]['r'], recs[l]['y'], recs[l]['r'])
                      for k in eb for l in range(n) if l != k and l not in kb)
            pairsP = te.find_pairs([recs[k]['y0'] for k in range(n)], set(kb)) if okE else None
            if pairsP is not None:
                regsP = [(recs[k]['y'], recs[k]['r']) for k in range(n) if k not in kb]
                for need_kill in ((True, False) if allow_escK else (False,)):
                    prsP = []
                    for (i1, i2) in pairsP:
                        pr = tp.pair_record(R, te, recs[i1]['y0'], recs[i2]['y0'], rc, h, a, b, DY, regsP,
                                            DF=te.TRUNC['DF'], DM=te.TRUNC['DM'], DK=te.TRUNC['DK'], need_kill=need_kill)
                        if not pr['ok']:
                            prsP = None
                            break
                        prsP.append(pr)
                    if prsP is None or not all(te.tm_disjoint(R, (P1['z'][0][:4], np.zeros(4)), P1['r'] + P1['E'],
                                                              (P2['z'][0][:4], np.zeros(4)), P2['r'] + P2['E'])
                                               for i1, P1 in enumerate(prsP) for P2 in prsP[i1 + 1:]):
                        continue
                    if need_kill and not eb:

                        out = dict(ok=True, pair=True, npairs=len(prsP), why=[], allg=allg)
                        out['b3good'], out['b3esc'] = b3([recs[k] for k in range(n) if k not in bad])
                        if want_records:
                            out['recs'] = [recs[k] for k in range(n) if k not in bad]
                            out['pairrecs'] = prsP
                            out['pairrec'] = prsP[0]
                        return out
                    escgs = [genuine_zero(g_grid(R, recs[k]['y'], rc, h)) for k in eb]
                    out = dict(ok=False, pair=False, esc=True, escP=not need_kill, escK=need_kill, escidxs=eb, escgs=escgs,
                               npairs=len(prsP), escg=all(escgs), why=['kill'], nfail=len(bad), allg=allg, b3good=False, b3esc=False)
                    if want_records:
                        out['recs'] = [recs[k] for k in range(n) if k not in bad]
                        out['escrecs'] = [recs[k] for k in eb]
                        out['pairrecs'] = prsP
                    return out

    if len(bad) % 2 != 0 or len(bad) > 2 * KMAX:
        return dict(ok=False, pair=False, why=why, nfail=len(bad))
    cent = [recs[k]['y0'] for k in range(n)]
    pairs = te.find_pairs(cent, bad)
    if pairs is None:
        return dict(ok=False, pair=False, why=why + ['pair:nopairing'], nfail=len(bad))
    regs = [(recs[k]['y'], recs[k]['r']) for k in range(n) if k not in bad]
    prs = []
    for (i1, i2) in pairs:
        pr = tp.pair_record(R, te, recs[i1]['y0'], recs[i2]['y0'], rc, h, a, b, DY, regs,
                            DF=te.TRUNC['DF'], DM=te.TRUNC['DM'], DK=te.TRUNC['DK'])
        if not pr['ok']:
            return dict(ok=False, pair=False, why=why + ['pair:' + pr['why']], nfail=len(bad))
        prs.append(pr)
    for k1 in range(len(prs)):
        for k2 in range(k1 + 1, len(prs)):
            P1, P2 = prs[k1], prs[k2]
            if not te.tm_disjoint(R, (P1['z'][0][:4], np.zeros(4)), P1['r'] + P1['E'],
                                  (P2['z'][0][:4], np.zeros(4)), P2['r'] + P2['E']):
                return dict(ok=False, pair=False, why=why + ['pair:pdisj'], nfail=len(bad))
    out = dict(ok=True, pair=True, npairs=len(prs), why=[], allg=allg)
    out['b3good'], out['b3esc'] = b3([recs[k] for k in range(n) if k not in bad])
    if want_records:
        out['recs'] = [recs[k] for k in range(n) if k not in bad]
        out['pairrecs'] = prs
        out['pairrec'] = prs[0]
    return out
