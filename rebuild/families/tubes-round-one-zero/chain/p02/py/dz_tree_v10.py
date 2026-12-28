import os, sys, json, time, math, subprocess, collections
ARG = sys.argv[:]; A = '@ROOT@/'; sys.path[:0] = [A + 'p02/py', A + 'p21/tools']; import dz_exact_v4 as Z, dz_cov_v5 as CV, tmfast_v5 as FT, numpy as np
FT.on(Z.T); G, T, TW, KC, GR, EL, SZ, KG3, EM, LW = Z.G, Z.T, Z.TW, Z.KC, Z.GR, Z.EL, Z.SZ, Z.KG3, Z.EM, Z.LW; KS = G.kits(64, 192); K = KS[5]; O = G.C.rops(K); MON = np.array(T.monos(5)); GSx = np.linspace(-1, 1, 5); C125 = np.array([[a, b, c] for a in GSx for b in GSx for c in GSx]); M125 = np.prod(C125[:, None, :] ** MON[None, :, :], axis=2); AF = np.c_[np.ones(125), C125]
JS = [int(c) for c in (ARG[6] if len(ARG) > 6 else '012')]; RWS = [q for q in Z.RWS if q[0] in JS]; SRV = None
def ask(rec, paths):
    global SRV
    if SRV is None or SRV.poll() is not None: SRV = subprocess.Popen([sys.executable, '-B', A + 'p21/tools/lk_recserver_v6.py'], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
    SRV.stdin.write(json.dumps(dict(rec=rec, paths=paths, nc=0)) + '\n'); SRV.stdin.flush(); ln = SRV.stdout.readline(); a = json.loads(ln) if ln else dict(error='record server died')
    if isinstance(a, dict): raise RuntimeError(a['error'])
    return a
def poly(x):
    a, b = FT.vec(K, x[0].v, T, np), FT.vec(K, x[1].v, T, np)
    if a is None or b is None: d0, d1 = T.digits(K, x[0]), T.digits(K, x[1]); ms = T.monos(5); a = np.array([d0[m] / 2 ** 64 for m in ms]); b = np.array([d1[m] / 2 ** 64 for m in ms])
    return a + 1j * b, (x[0].e + x[1].e) / 2 ** 64
wt = lambda c: np.array([np.abs(c)[MON[:, a] > 0].sum() for a in range(3)])
def hulls(PL):
    out = np.zeros((5, Z.ND))
    for k, z in enumerate(PL):
        if z is None: continue
        r0, r1, i0, i1 = z.real.min(), z.real.max(), z.imag.min(), z.imag.max(); w = .05 * max(r1 - r0, i1 - i0) + 1e-7; v = Z.VF; out[k] = np.minimum(v[:, 0] * (r0 - w), v[:, 0] * (r1 + w)) - np.maximum(v[:, 1] * (i0 - w), v[:, 1] * (i1 + w))
    return out
def rect(z, w=.03):
    r0, r1, i0, i1 = z.real.min(), z.real.max(), z.imag.min(), z.imag.max(); e = w * max(r1 - r0, i1 - i0) + 1e-9 * (abs(r0) + abs(i0)); return (r0 - e, r1 + e, i0 - e, i1 + e)
def fit(j, v, bx, om):
    with np.errstate(all='ignore'): w = np.abs((v['X2'] / v['X1']) ** 3 * v['m5'] * v['a3']) ** (1 / 3.)
    if not np.isfinite(w).all() or w.max() == 0: return None
    co, *_ = np.linalg.lstsq(AF * w[:, None], np.ones(125), rcond=None); s1 = AF @ co
    if s1.min() <= .1 * s1.max(): return None
    s = s1 * om if j == 0 else s1; q = v['X2'] / v['X1'] * s1; c = q ** 3 * v['m5']; pc, h = bx; c4 = [co[0] - sum(co[i + 1] * pc[i] / h[i] for i in range(3))] + [co[i + 1] / h[i] for i in range(3)]
    PA = [-np.ones(125, complex), None, None, c * v['a3'], c * v['op'] * s]; b = [v['H0'], v['H1'] * s, q * v['K1'] * s, q * v['K2'] * s ** 2]; rs = lambda x: (float(x.min()), float(x.max()), 0., 0.); R = dict(q=rect(c), a3=rect(v['a3']) if j else (float(v['a3'].real.min()), float(v['a3'].real.max()), 0., 0.), op=rs(v['op'].real), sig=(max(1e-300, float(s.min())), float(s.max()), 0., 0.), A3=rect(PA[3]), A4=rect(PA[4]))
    if j == 0 and (R['q'][2] > 0 or R['q'][3] < 0): return c4, (0, -1), 0., PA, b, s
    n, a = CV.FC(R).cover(); far = a; best = (len(n), -1) if n else None
    if not n:
        for pv in range(4):
            x = b[pv]
            if np.abs(x).min() == 0 or np.abs(x / x[62] - 1).max() > .95: continue
            n, a = CV.FC(dict(R, P=[rect(y / x) for y in b])).cover()
            if n and (best is None or len(n) < best[0]): best = (len(n), pv)
            far = max(far, a)
    return c4, best, far, PA, b, s
class Box:
    def __init__(s, rec0, path, sgn, js=None):
        s.md = 0; s.go(rec0, path, sgn, js)
        if s.kind is None and s.e14 is not None:
            keep = dict(s.__dict__); s.md = 1; s.go(rec0, path, sgn, js, True)
            if s.kind is None and (keep['sc'] or -99) >= (s.sc or -99): s.__dict__.update(keep)
    def go(s, rec0, path, sgn, js=None, again=False):
        s.path = path; s.kind = None; s.why = ''; s.ax = None; s.sgn = sgn; s.up = 0; s.sc = 0.; r = None; e14 = s.e14 if again else None; s.e14 = e14; [s.__dict__.pop(q, None) for q in ('fs', 'l1', 'tl', 'wd')]; rw = RWS if js is None else [q for q in Z.RWS if q[0] in js]
        for i in (range(len(path), 0, -1) if not again else ()):
            r = ask(rec0, [path[:i]])[0]
            if r is not None: s.up = len(path) - i; break
        if not again:
            if r is None: r = {k: rec0[k] for k in ('box', 'seed', 'radii')}; s.up = len(path)
            c = dict(pc=[int(v) for v in r['box']['pc']], h=[int(v) for v in r['box']['h']], x0=r['seed']['x0'], y0=r['seed']['Y0'], rR=[int(v) for v in r['radii']['rR']], rI=[int(v) for v in r['radii']['rI']]); s.rec = c; KM, OM, env = G.root_env(c, KS); pc, h = [v / 2 ** 64 for v in c['pc']], [v / 2 ** 64 for v in c['h']]
            for ax, k in path[len(path) - s.up:]: env = [G.RT.cres(KM, ax, bool(k), z) for z in env]; h[ax] /= 2; pc[ax] += h[ax] if k else -h[ax]
            s.bx = (pc, h); e9 = [T.ccast(KM, K, z) for z in env[:9]]; mt = G.try_m(K, O, e9, [], sgn)
            if mt: s.kind = 'm'; s.tx = mt; s.sc = 100.; return
            rg = SZ.regs(K, O, e9)
            if rg is None: s.why = 'registers'; return
            ex, s.rtx = rg; s.e14 = e9 + ex
        st = Z.base(sgn, s.md); r = s.run(st)
        if r is None: return
        for k in (Z.UE,):
            if SZ.lB(s.W(k)) <= 0: s.why = 'slot %s holds 0' % Z.name(k); s.fs = k; s.l1 = float(np.abs(s.pol(k)[0][1:]).sum() + s.pol(k)[1]); s.sc = None; return
        s.rows = {}; om = s.val(Z.OM).real; s.open = []
        for j, sg, d in rw:
            v = {n: s.val(k) * (sg if n in ('a3', 'K1') else 1) for n, k in d.items()}; v['m5'] = s.val(Z.M5); v['op'] = s.val(Z.OP); q = fit(j, v, s.bx, om)
            if q is None or q[1] is None:
                s.why = s.why or 'fit (%d,%+d)' % (j, sg); s.open.append((j, sg, None if q is None else round(float(q[2]), 3)))
                with np.errstate(all='ignore'): w = [np.abs(v[n] / v[n][62] - 1).max() for n in ('X1', 'X2', 'K2', 'H0', 'K1')]
                s.wd = max(getattr(s, 'wd', 0.), float(np.nan_to_num(np.mean(np.minimum(w, 50.)), nan=50.))); continue
            s.rows[(j, sg)] = (q[0], q[1][1])
        if s.open: s.sc = 40. + 10. * len(s.rows) / len(rw) - 5 * math.log2(s.wd + 1e-3); return
        n = Z.N0
        for j, sg, d in Z.RWS: co, pv = s.rows.get((j, sg), ([1., 0, 0, 0], -1)); st = st + Z.tail(n, j, d, co, pv); n += Z.NT
        r = s.run(st)
        if r is None: s.why = 'tail ' + s.why; s.tl = True; return
        n = Z.N0; s.cov = []; tot = 0
        for j, sg, d in Z.RWS:
            if (j, sg) not in s.rows: n += Z.NT; continue
            co, pv = s.rows[(j, sg)]; b = lambda i: s.W(n + i); neg = SZ.cN
            if j == 0 and SZ.lB(s.W(d['X1'])) > 0 and (b(4)[2] > 0 or b(4)[3] < 0): s.cov.append((j, sg, ('im',), 0)); n += Z.NT; continue
            if b(0)[0] <= 0 or SZ.lB(s.W(d['X1'])) <= 0 or (j == 0 and s.W(Z.OM)[1] <= 0): s.why = 'sigma or X1 low'; s.sc = 48.; return
            R = dict(q=b(4), a3=(s.W(d['a3']) if sg > 0 else neg(s.W(d['a3']))), op=s.W(Z.OP), sig=b(1), A3=b(5) if sg > 0 else neg(b(5)), A4=b(6))
            if R['sig'][0] <= 0: s.why = 'sigma low'; s.sc = 48.; return
            if j == 0: R['a3'] = R['a3'][:2] + (Z.Fr(0), Z.Fr(0))
            if pv >= 0:
                if SZ.lB(s.W([d['H0'], n + 7, n + 9, n + 10][pv])) <= 0: s.why = 'pivot low'; s.sc = 50.; return
                R['P'] = [b(12), b(13), b(14) if sg > 0 else neg(b(14)), b(15)]
            cv, x = CV.solve(R, j)
            if cv is None:
                s.why = 'cover (%d,%+d)' % (j, sg); s.x = x; ks = [n + 5, n + 6] + ([n + 12, n + 13, n + 14, n + 15] if pv >= 0 else []); s.data = (j, sg, x, pv, [(k - n, s.pol(k)[0][0], s.pol(k)[1], wt(s.pol(k)[0])) for k in ks]); s.R = R; s.sc = 60. + 10. * len(s.cov) / len(rw) - 5 * math.log2(1e-3 + max(sum(wt(s.pol(k)[0])) + s.pol(k)[1] for k in ks[:2])); return
            s.cov.append((j, sg, cv, x)); tot += len(cv); n += Z.NT
        r = s.W(Z.OP); sl, sh = EM.sqrt_lo(r[0] - 1), EM.sqrt_hi(r[1] - 1); rX = s.W(Z.X2R); s.lab = [int(x) for x in LW.lawLbl(rX, EM.ryof(rX, sl, sh), LW.uMix1(sl, sh), sl, sh)]; s.segs = tot; s.kind = 'z'; s.sc = 100.
    def run(s, st):
        ref = {i: SZ.cen(K, z) for i, z in enumerate(s.e14)}
        try: EL.run_pt(st, ref); s.gr = GR.grade_lean(st, 14, ref, ix={i: 0 for i in range(14)}); s.kins, s.regof = KC.compile_prog(s.gr['gsteps'], 14); s.rgs, f, ff = TW.run_kins(K, O, list(s.e14), [tuple(x) for x in s.kins])
        except Exception as q: s.why = 'run %s' % type(q).__name__; s.sc = -60.; return None
        s.exl = s.gr['exlist']
        if f: return True
        sl = {r: q for q, r in s.regof.items()}.get(ff[2]); c, e = poly(G.C.tget(O, s.rgs, ff[2])); s.rat = (np.abs(c[1:]).sum() + e) / (abs(c[0]) + 1e-300); s.er = e / (np.abs(c).sum() + 1e-300); s.ax = int(np.argmax(wt(c))); s.why = 'rcp %s' % Z.name(sl); s.pos = ff[0]; s.fs = sl; s.l1 = (np.abs(c[1:]).sum() + e) * 2. ** (-(s.exl[sl] if sl is not None and sl < len(s.exl) else 0)); s.sc = None; return None
    def W(s, k): return SZ.rcb(K, s.exl[k] if k < len(s.exl) else 0, KG3.hd_of(K, O, s.rgs, s.regof, k))
    def pol(s, k): c, e = poly(G.C.tget(O, s.rgs, s.regof[k])); f = 2. ** (-(s.exl[k] if k < len(s.exl) else 0)); return c * f, e * f
    def val(s, k): return M125 @ s.pol(k)[0]
def score(c, b):
    if c.sc is not None: return c.sc
    t_ = 26. if getattr(c, 'tl', False) else 0.
    if getattr(b, 'fs', None) == c.fs: return 20. + t_ - 3 * math.log2(max(c.l1, 1e-300) / max(b.l1, 1e-300))
    if getattr(b, 'fs', None) is None or c.fs < b.fs: return 12. + t_ - min(4., max(0., math.log2(max(c.rat, 1e-3)))) if hasattr(c, 'rat') else 10. + t_
    return 30. + t_ - min(4., max(0., math.log2(max(getattr(c, 'rat', 1.), 1e-3))))
def one(l):
    o = json.loads(l); lf = o['mylift']; sgn = 1 if lf == 'A' else -1; t0 = time.time(); rec = {c: o[c] for c in ('id', 'chart', 'box', 'seed', 'radii', 'orders', 'kit') if c in o}; rec['cls'] = 'mix1'; rec.setdefault('id', o['lean'][2]); hd = dict(constant=o['lean'][1] + '.' + o['lean'][2], lift=lf, cls=o.get('stop', ['', '', '?'])[2]); lv = []; op = []; n = 0; why = collections.Counter(); st = [([], None)]
    while st:
        p, b = st.pop()
        if time.time() - t0 > float(ARG[4]): op.append((len(p), 'time', 1 + len(st))); break
        try:
            if b is None: b = Box(rec, p, sgn); n += 1
            if b.kind: lv.append((b.kind, p, [[j, sg, [float(z) for z in c], pv] for (j, sg), (c, pv) in b.rows.items()] if b.kind == 'z' else [], b.segs if b.kind == 'z' else 0, b.lab if b.kind == 'z' else [])); continue
            why[b.why] += 1
            if len(p) >= int(ARG[3]): op.append((len(p), b.why, round(float(b.sc if b.sc is not None else -1), 1), ''.join('%d%d' % tuple(q) for q in p)))
            else:
                best = None
                for ax in range(3):
                    ch = [Box(rec, p + [[ax, k]], sgn) for k in (0, 1)]; n += 2; sc = sum(score(c, b) for c in ch) - 4 * sum(1 for q in p if q[0] == ax) * (sum(c.up > 0 for c in ch) > 0)
                    if best is None or sc > best[0]: best = (sc, ch)
                    if all(c.kind for c in ch): break
                st += [(c.path, c) for c in reversed(best[1])]
        except Exception as e: op.append((len(p), 'ERROR %r' % e)); break
        if len(op) >= 4: break
    return dict(hd, ok=not op, nz=sum(1 for x in lv if x[0] == 'z'), nm=sum(1 for x in lv if x[0] == 'm'), boxes=n, up=0, segs=sum(x[3] for x in lv), foreign=sum(1 for x in lv if x[0] == 'z' and x[4] != [18]), sec=round(time.time() - t0, 1), op=op, why=why.most_common(6), leaves=lv if not op else None)
if __name__ == '__main__':
    from multiprocessing import get_context
    L = [l for l in open(ARG[1]) if l.strip()]; RS = []
    with get_context('fork').Pool(int(ARG[5])) as p, open(ARG[2], 'w') as g:
        for r in p.imap_unordered(one, L): g.write(json.dumps(r) + '\n'); g.flush(); RS.append(r); print(r['constant'], r['lift'], 'class', r['cls'], 'OK' if r['ok'] else 'OPEN', {k: r[k] for k in ('nz', 'nm', 'boxes', 'up', 'segs', 'foreign', 'sec')}, r['op'][:2], r['why'][:4], flush=True)
    for c in sorted({r['cls'] for r in RS}): print('CLASS', c, 'closed', sum(1 for r in RS if r['cls'] == c and r['ok']), 'of', sum(1 for r in RS if r['cls'] == c), sorted((r['nz'], r['nm']) for r in RS if r['cls'] == c and r['ok']))
