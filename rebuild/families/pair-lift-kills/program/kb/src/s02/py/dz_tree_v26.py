""
import os, sys, json, time, math, subprocess, collections, re
ARG = sys.argv[:]; A = '@KIT@/kb/src/'; sys.path[:0] = [A + 's02/py', A + 's28/tools']; import dz_exact_v11 as Z, dz_cov_v7 as CV, tmfast_v5 as FT, numpy as np
FT.on(Z.T); G, T, TW, KC, GR, EL, SZ, KG3, EM, LW = Z.G, Z.T, Z.TW, Z.KC, Z.GR, Z.EL, Z.SZ, Z.KG3, Z.EM, Z.LW; DEG = int(os.environ.get('DZ_DEG', 5)); KS = G.kits(64, 192); K = KS[DEG]; O = G.C.rops(K); _W = [192]; KX = {192: 40, 160: int(os.environ.get('DZ_KX', 20))}; MON = np.array(T.monos(DEG)); GSx = np.linspace(-1, 1, 5); C125 = np.array([[a, b, c] for a in GSx for b in GSx for c in GSx]); M125 = np.prod(C125[:, None, :] ** MON[None, :, :], axis=2); AF = np.c_[np.ones(125), C125]
JS = [int(c) for c in (ARG[6] if len(ARG) > 6 else '012')]; SRV = None
def ask(rec, paths):
    global SRV
    if SRV is None or SRV.poll() is not None: SRV = subprocess.Popen([sys.executable, '-B', A + 's28/tools/lk_recserver_v6.py'], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
    SRV.stdin.write(json.dumps(dict(rec=rec, paths=paths, nc=0)) + '\n'); SRV.stdin.flush(); ln = SRV.stdout.readline(); a = json.loads(ln) if ln else dict(error='record server died')
    if isinstance(a, dict): raise RuntimeError(a['error'])
    return a
def poly(x):
    a, b = FT.vec(K, x[0].v, T, np), FT.vec(K, x[1].v, T, np)
    if a is None or b is None: d0, d1 = T.digits(K, x[0]), T.digits(K, x[1]); ms = T.monos(DEG); a = np.array([d0[m] / 2 ** 64 for m in ms]); b = np.array([d1[m] / 2 ** 64 for m in ms])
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
def fit(j, v, bx, om, und=False):
    try:
        with np.errstate(all='ignore'): return fit_(j, v, bx, om, und)
    except (OverflowError, ZeroDivisionError, np.linalg.LinAlgError): return None
def dvals(j, v, om):
    x3 = v['X1'] ** 3 * (om ** 2 if j == 0 else 1); xy = v['X1'] * v['X2'] ** 2; xy = xy * v['ell']; return [3 * v['m5h'] * v['FS'] * v['HT'] * x3, xy * v['H0'], xy * v['H1'], v['ell'] * v['em'] * v['Gp'] * (1 if j == 0 else v['Om']) * v['X2'] ** 3]
def fit_(j, v, bx, om, und=False):
    c0 = {k: rect(v[k]) for k in ('m5', 'H0', 'H1', 'K1', 'K2')}; rs = lambda x: (float(x.min()), float(x.max()), 0., 0.); c0['a3'] = rect(v['a3']) if j else rs(v['a3'].real); c0['op'] = rs(v['op'].real); best = None; far = 0.; c4 = [1., 0., 0., 0.]
    with np.errstate(all='ignore'): w = np.abs((v['X2'] / v['X1']) ** 3 * v['m5'] * v['a3']) ** (1 / 3.); ch = np.abs(v['X1'] / v['X1'][62] - 1).max()
    if np.isfinite(w).all() and w.max() > 0 and ch < .9 and not und:
        co, *_ = np.linalg.lstsq(AF * w[:, None], np.ones(125), rcond=None); s1 = AF @ co; q = v['X2'] / v['X1'] * s1; c = q ** 3 * v['m5']; pc, h = bx
        if s1.min() > .1 * s1.max():
            s = s1 * om if j == 0 else s1; c4 = [co[0] - sum(co[i + 1] * pc[i] / h[i] for i in range(3))] + [co[i + 1] / h[i] for i in range(3)]; R = dict(c0, q=rect(c), sig=(max(1e-300, float(s.min())), float(s.max()), 0., 0.), A3=rect(c * v['a3']), A4=rect(c * v['op'] * s))
            if j == 0 and (R['q'][2] > 0 or R['q'][3] < 0): return c4, (0, -1), 0.
            low = j == 0 and om.min() <= 1e-3 * om.max(); n, a = (None, 0.) if low else CV.FC(R).cover(); far = a; best = (len(n), -1) if n else None
            if not n and not low:
                b = [v['H0'], v['H1'] * s, q * v['K1'] * s, q * v['K2'] * s ** 2]
                for pv in range(4):
                    x = b[pv]
                    if np.abs(x).min() == 0 or np.abs(x / x[62] - 1).max() > .95: continue
                    n, a = CV.FC(dict(R, P=[rect(y / x) for y in b])).cover()
                    if n and (best is None or len(n) < best[0]): best = (len(n), pv)
                    far = max(far, a)
    if best is None: n, a = CV.FC(dict(c0, Q=rect(v['X2'] ** 3 * v['m5']), X=rect((v['X1'] * (om if j == 0 else 1.)) ** 3), D=[rect(z) for z in dvals(j, v, om)])).cover(); best = (len(n), -2) if n else None; far = max(far, a)
    return c4, best, far
def solve_(R, j):
    try:
        with np.errstate(all='ignore'): return CV.solve(R, j)
    except (OverflowError, ZeroDivisionError): return None, 0.
NEVER = (0, 1, 4, 5, 8, 9, 12, 13, 2, 10, 16, 17, 19, 22, 26, 27)      # CFDZ.never1
class Box:
    def __init__(s, rec0, path, sgn, js=None, lim=99):
        s.lim = lim; s.md = (1, 1); s.go(rec0, path, sgn, js); s.more(lambda md: s.go(rec0, path, sgn, js, True))
    def more(s, run):
        """the other normalisers: T multiplied out (td = 0), L multiplied out (ld = 0)"""
        tried = {s.md}
        while s.kind is None and s.e14 is not None:
            c = ([(0, s.md[1])] if s.md[0] and (s.why.startswith('rcp T') or getattr(s, 'Tr', 0) > .25) else []) + ([(s.md[0], 0)] if s.md[1] and (s.why.startswith('rcp L') or getattr(s, 'Lr', 0) > .25) else []); c = [q for q in c if q not in tried]
            if not c: break
            nx = c[0]; tried.add(nx); keep = dict(s.__dict__) if not s.why.startswith('rcp') else None; s.md = nx; run(nx)
            if s.kind is None and keep is not None and (keep['sc'] or -99) >= (s.sc or -99): s.__dict__.update(keep); break
    def go(s, rec0, path, sgn, js=None, again=False):
        s.path = path; s.kind = None; s.why = ''; s.ax = None; s.sgn = sgn; s.up = s.up if again else 0; s.sc = 0.; r = None; e14 = s.e14 if again else None; s.e14 = e14; s.share = None; [s.__dict__.pop(q, None) for q in (('fs', 'l1', 'tl', 'wd', 'Tr', 'Lr') if not again else ('fs', 'l1', 'tl', 'wd'))]; js = JS if js is None else js
        for i in (range(min(len(path), s.lim), 0, -1) if not again else ()):
            r = ask(rec0, [path[:i]])[0]
            if r is not None: s.up = len(path) - i; break
        if not again:
            if r is None: r = {k: rec0[k] for k in ('box', 'seed', 'radii')}; s.up = len(path)
            c = dict(pc=[int(v) for v in r['box']['pc']], h=[int(v) for v in r['box']['h']], x0=r['seed']['x0'], y0=r['seed']['Y0'], rR=[int(v) for v in r['radii']['rR']], rI=[int(v) for v in r['radii']['rI']]); s.rec = c; KM, OM, env = G.root_env(c, KS); pc, h = [v / 2 ** 64 for v in c['pc']], [v / 2 ** 64 for v in c['h']]
            for ax, k in path[len(path) - s.up:]: env = [G.RT.cres(KM, ax, bool(k), z) for z in env]; h[ax] /= 2; pc[ax] += h[ax] if k else -h[ax]
            s.bx = (pc, h); s.rel = [list(q) for q in path[len(path) - s.up:]]; e9 = s.e9 = [T.ccast(KM, K, z) for z in env[:9]]; mt = G.try_m(K, O, e9, [(int(a_), bool(k_)) for a_, k_ in s.rel], sgn)
            if mt: s.kind = 'm'; s.tx = '.a (%s)' % mt; s.sc = 100.; return
            rg = SZ.regs(K, O, e9)
            if rg is None: s.why = 'registers'; return
            ex, s.rtx = rg; s.e14 = e9 + ex
        s.core(js, again)
    def core(s, js, again):
        sgn = s.sgn
        if not again: v = {i: SZ.cen(K, z) for i, z in enumerate(s.e14)}; EL.run_pt(SZ.steps(sgn)[:21], v); s.fm = Z.P4.choose({n: v[i] for i, n in enumerate(Z.P4.C0 + Z.P4.BASE)})
        pg = s.pg = Z.prog(sgn, s.fm + s.md, (0, 0) if s.md[0] else (KX[_W[0]],) * 2); st = pg.st; rw = [q for q in pg.RWS if q[0] in js]; r = s.run(st)
        if r is None: return
        for k in pg.UE:
            if SZ.lB(s.W(k)) <= 0: s.why = 'slot %s holds 0' % s.pg.name(k); s.fs = k; s.l1 = float(np.abs(s.pol(k)[0][1:]).sum() + s.pol(k)[1]); s.sc = None; return
        s.rows = {}; s.vv = {}; om = s.val(s.pg.OM).real; s.open = []
        for j, sg, d in rw:
            v = {n: s.val(k) * (sg if n in ('a3', 'K1') else 1) for n, k in d.items()}; v['m5'] = s.val(s.pg.M5); v['op'] = s.val(s.pg.OP); v.update({n: s.val(pg.ix[n]) for n in ('HT', 'm5h', 'ell', 'em')}); s.vv[(j, sg)] = v; q = fit(j, v, s.bx, om)
            if q is None or q[1] is None:
                s.why = s.why or 'fit (%d,%+d)' % (j, sg); s.open.append((j, sg, None if q is None else round(float(q[2]), 3)))
                with np.errstate(all='ignore'): w = [np.abs(v[n] / v[n][62] - 1).max() for n in ('X1', 'X2', 'K2', 'H0', 'K1')]
                w = [(np.log2(1 + min(z, 1e3)) if np.isfinite(z) else 10.) + 1. * math.log2(1 + min(1e4, s.pol(d[n])[1] / (abs(s.pol(d[n])[0][0]) + 1e-300))) for z, n in zip(w, ('X1', 'X2', 'K2', 'H0', 'K1'))]; s.wd = max(getattr(s, 'wd', 0.), float(np.mean(w))); continue
            s.rows[(j, sg)] = (q[0], q[1][1])
        if s.open:
            q = [wt(s.pol(d[n])[0] / (abs(s.pol(d[n])[0][0]) + 1e-300)) for j, sg, d in rw if any((j, sg) == z[:2] for z in s.open) for n in ('X1', 'X2', 'K2', 'H0', 'K1')]; q = sum(np.minimum(z, 20.) / (z.sum() + 1e-300) for z in q); s.share = q / (q.sum() + 1e-300)
            if s.wd > 18.:                                                        # everything wide: judge by L and T, the letters say nothing
                f = [s.pol(pg.ix[n]) for n in ('L', 'T')]; s.why = 'wide'; s.fs = pg.ix['T']; s.l1 = float(sum(min(1e6, (np.abs(c[1:]).sum() + e) / (abs(c[0]) + 1e-300)) for c, e in f)) + 1e-9; s.rat = s.l1; s.sc = None; q = sum(wt(c) / (np.abs(c).sum() + 1e-300) for c, e in f); s.share = q / (q.sum() + 1e-300); return
            s.sc = 40. + 10. * len(s.rows) / len(rw) - 4 * s.wd - (0 if s.wd > 1 else 3 * math.log2(s.wd + 1e-3)); return
        s.und = set()
        while True:
            r = s.last(st)
            if r is None: break
            if r[0] != 'und' or r[1] in s.und: return
            s.und.add(r[1]); j, sg = r[1]; q = fit(j, s.vv[r[1]], s.bx, om, True)
            if q is None or q[1] is None: return
            s.rows[r[1]] = (q[0], q[1][1]); s.why = ''; s.tl = False
        s.segs = s.tot
        if getattr(s, 'flipd', False): s.kind = 'z'; s.sc = 100.; return
        r = s.W(s.pg.OP); sl, sh = EM.sqrt_lo(r[0] - 1), EM.sqrt_hi(r[1] - 1); rX = s.W(s.pg.X2R); s.lab = [int(x) for x in LW.lawLbl(rX, EM.ryof(rX, sl, sh), LW.uMix1(sl, sh), sl, sh)]; s.nrun = 1
        if not EM.s_ok(r, sl, sh): s.why = 's bounds'; s.sc = 60.; return
        if len(js) < 3: s.kind = 'z'; s.sc = 100.; s.tx = ''; return
        subs = [(0, s.runtext())]
        for ch in s.lab:
            if ch in NEVER or (ch == 31 and sh < 1): continue
            if ch & 18 != 18: s.why = 'law %d' % ch; s.sc = 55.; s.share = np.array([.05, .05, .9]); return
            if any(k == ch & 5 for k, _ in subs): continue
            tx = s.flip(ch & 5); s.nrun += 1
            if tx is None: s.why = 'law run %d' % ch; s.sc = 70.; return
            subs.append((ch & 5, tx))
        s.tx = '.dz { path := %s, sl := %s, sh := %s, subs := [%s] }' % (G.lpath([(int(a), bool(k)) for a, k in s.rel]), SZ.num(sl), SZ.num(sh), ', '.join('(%d, %s)' % q for q in subs)); s.kind = 'z'; s.sc = 100.
    def flip(s, key):
        """text of the run with the signs `key` (bit 2: s negated, bit 0: a2 negated) on the same tubes, or None"""
        e = list(s.e9)
        if key & 4: e[2] = T.cneg(e[2])
        if key & 1: e[3] = T.cneg(e[3])
        rg = SZ.regs(K, O, e)
        if rg is None: return None
        f = Box.__new__(Box); pc, h = s.bx; f.__dict__.update(path=s.path, sgn=s.sgn, up=s.up, rel=s.rel, e9=e, rec=s.rec, md=(1, 1), flipd=True, kind=None, why='', sc=0., share=None, ax=None, e14=e + rg[0], rtx=rg[1])
        f.bx = (pc[:2] + [-pc[2]], h[:2] + [-h[2]]) if key & 4 else s.bx; f.core(JS, False)
        def again(md): f.kind = None; f.why = ''; f.sc = 0.; [f.__dict__.pop(q, None) for q in ('fs', 'l1', 'tl', 'wd')]; f.core(JS, True)
        f.more(again)
        if f.kind == 'z': s.segs += f.segs; return f.runtext()
        return None
    def runtext(s):
        """the data CFDZ.RunD of this run"""
        pg = s.pg; n = pg.N0; Lf, mf, yf, td, ld = pg.mode; nd = [35, 36, pg.ix[Z.P4.UB[Lf]], pg.ix[Z.P4.IV[mf] or Z.P4.UB[Lf]]]; tls = []; cv = {q[:2]: q[2] for q in s.cov}; z = SZ.zz
        for j, sg, d in pg.RWS:
            co, pv = s.rows[(j, sg)]; c = cv[(j, sg)]; nd += [35, pg.M5] + [d[k] for k in ('a3', 'H0', 'H1', 'K1', 'K2')]; P = {-2: 5, -1: 0}.get(pv, pv + 1)
            nd += [n + 2, n + 3, n + 4, n + 6, n + 7, n + 9] if pv == -2 else [d['X1'], n + 1, n + 4, n + 5, n + 6] + ([[d['H0'], n + 7, n + 9, n + 10][pv], n + 12, n + 13, n + 14, n + 15] if pv >= 0 else [])
            g = lambda b, kd, k: '{ b := %s, kd := %d, vr := %s, vi := %s }' % (SZ.num(b), kd, z(int(CV.VT[k][0])), z(int(CV.VT[k][1]))); sg_ = [] if c[0] == 'im' else c[:-1]; tl = (0, 0, 0) if c[0] == 'im' else (0,) + tuple(c[-1][1:])
            tls.append('{ pv := %d, %s, segs := [%s], tl := %s }' % (P, ', '.join('c%d := %s' % (i, z(0 if pv == -2 else Z.dyc(x))) for i, x in enumerate(co)), ', '.join(g(*q) for q in sg_), g(Z.Fr(tl[0]), tl[1], tl[2]))); n += Z.NT
        nd = sorted(set(nd)); rows = ', '.join(G.hull([s.regof[k]] + list(KG3.hd_of(K, O, s.rgs, s.regof, k))) for k in nd); k = 1 if td else 2 ** KX[_W[0]]
        return '{ rg := %s, md := { Lf := %d, mf := %d, yf := %d, td := %d, ld := %d, K0 := %d, KT := %d }, tls := [%s], exL := %s, shs := %s, rows := [%s] }' % (s.rtx, {12: 1, 13: 2, 23: 3}[Lf], {'r13': 1, 'r12': 2, 'd23': 3, 'd12r': 4, 'd13r': 5, 'd12': 6}[mf], yf, td, ld, k, k, ', '.join(tls), G.ilist(s.exl), json.dumps(s.gr['shs']), rows)
    def last(s, st):
        rw = s.pg.RWS; neg = SZ.cN
        n = s.pg.N0
        for j, sg, d in s.pg.RWS: co, pv = s.rows.get((j, sg), ([1., 0, 0, 0], -1)); st = st + Z.tail(s.pg, n, j, d, co, pv); n += Z.NT
        r = s.run(st)
        if r is None:
            s.why = 'tail ' + s.why; s.tl = True; m = re.match(r'tail rcp (X1|H0|K1|K2|H1)_(\d)([pm]?)$', s.why) or re.match(r'tail rcp \w+\((\d),([+-]\d)\)$', s.why); ks = [k for k in s.rows if s.rows[k][1] != -2 and m and ((len(m.groups()) == 3 and k[0] == int(m.group(2)) and (not m.group(3) or k[1] == (1 if m.group(3) == 'p' else -1))) or (len(m.groups()) == 2 and k == (int(m.group(1)), int(m.group(2)))))]; return ('und', ks[0]) if ks else ('no',)
        n = s.pg.N0; s.cov = []; tot = 0
        for j, sg, d in s.pg.RWS:
            if (j, sg) not in s.rows: n += Z.NT; continue
            co, pv = s.rows[(j, sg)]; b = lambda i: s.W(n + i); neg = SZ.cN
            c0 = {k: s.W(d[k]) for k in ('H0', 'H1', 'K1', 'K2', 'a3')}; c0.update(m5=s.W(s.pg.M5), op=s.W(s.pg.OP)); c0.update({k: neg(c0[k]) for k in ('K1', 'a3')} if sg < 0 else {}); F0 = Z.Fr(0)
            if j == 0: c0['a3'] = c0['a3'][:2] + (F0, F0)
            c0['op'] = c0['op'][:2] + (F0, F0)
            if pv == -2: R = dict(c0, Q=b(2), X=b(3), D=[b(4), b(6), b(7), b(9)])
            else:
                if j == 0 and SZ.lB(s.W(d['X1'])) > 0 and (b(4)[2] > 0 or b(4)[3] < 0): s.cov.append((j, sg, ('im',), 0)); n += Z.NT; continue
                if b(0)[0] <= 0 or SZ.lB(s.W(d['X1'])) <= 0 or b(1)[0] <= 0: s.why = 'sigma or X1 low'; s.sc = 48.; return ('und', (j, sg)) if s.why.startswith(('sigma', 'pivot', 'cover')) and s.rows.get((j, sg), (0, -2))[1] != -2 else ('no',)
                R = dict(c0, q=b(4), sig=b(1)[:2] + (F0, F0), A3=b(5) if sg > 0 else neg(b(5)), A4=b(6))
                if pv >= 0:
                    if SZ.lB(s.W([d['H0'], n + 7, n + 9, n + 10][pv])) <= 0: s.why = 'pivot low'; s.sc = 50.; return ('und', (j, sg)) if s.why.startswith(('sigma', 'pivot', 'cover')) and s.rows.get((j, sg), (0, -2))[1] != -2 else ('no',)
                    R['P'] = [b(12), b(13), b(14) if sg > 0 else neg(b(14)), b(15)]
            cv, x = solve_(R, j)
            if cv is None:
                s.why = 'cover (%d,%+d)' % (j, sg); s.x = x; ks = [n + 2, n + 3] if pv == -2 else [n + 5, n + 6] + ([n + 12, n + 13, n + 14, n + 15] if pv >= 0 else []); s.data = (j, sg, x, pv, [(k - n, s.pol(k)[0][0], s.pol(k)[1], wt(s.pol(k)[0])) for k in ks]); s.R = R; q = sum(wt(s.pol(k)[0]) for k in ks); s.share = q / (q.sum() + 1e-300); s.sc = 60. + 10. * len(s.cov) / len(rw) - 5 * math.log2(1e-3 + max(sum(wt(s.pol(k)[0])) + s.pol(k)[1] for k in ks[:2])); return ('und', (j, sg)) if s.why.startswith(('sigma', 'pivot', 'cover')) and s.rows.get((j, sg), (0, -2))[1] != -2 else ('no',)
            s.cov.append((j, sg, cv, x)); tot += len(cv); n += Z.NT
        s.tot = tot; return None
    def run(s, st):
        ref = {i: SZ.cen(K, z) for i, z in enumerate(s.e14)}
        try: EL.run_pt(st, ref); s.gr = GR.grade_lean(st, 14, ref, ix={i: 0 for i in range(14)}); s.kins, s.regof = KC.compile_prog(s.gr['gsteps'], 14); s.rgs, f, ff = TW.run_kins(K, O, list(s.e14), [tuple(x) for x in s.kins])
        except Exception as q: s.why = 'run %s' % type(q).__name__; s.sc = -60.; return None
        s.exl = s.gr['exlist']
        if f and s.md[0] and 'T' in s.pg.ix: c, e = s.pol(s.pg.ix['T']); s.Tr = (np.abs(c[1:]).sum() + e) / (abs(c[0]) + 1e-300)
        if f and s.md[1]: c, e = s.pol(s.pg.ix['L']); s.Lr = (np.abs(c[1:]).sum() + e) / (abs(c[0]) + 1e-300)
        if f: return True
        sl = {r: q for q, r in s.regof.items()}.get(ff[2]); c, e = poly(G.C.tget(O, s.rgs, ff[2])); s.rat = (np.abs(c[1:]).sum() + e) / (abs(c[0]) + 1e-300); s.er = e / (np.abs(c).sum() + 1e-300); s.ax = int(np.argmax(wt(c))); s.why = 'rcp %s' % s.pg.name(sl); s.pos = ff[0]; s.fs = sl; q = wt(c); s.share = q / (q.sum() + 1e-300); s.l1 = (np.abs(c[1:]).sum() + e) * 2. ** (-(s.exl[sl] if sl is not None and sl < len(s.exl) else 0)); s.sc = None; return None
    def W(s, k): return SZ.rcb(K, s.exl[k] if k < len(s.exl) else 0, KG3.hd_of(K, O, s.rgs, s.regof, k))
    def pol(s, k): c, e = poly(G.C.tget(O, s.rgs, s.regof[k])); f = 2. ** (-(s.exl[k] if k < len(s.exl) else 0)); return c * f, e * f
    def val(s, k): return M125 @ s.pol(k)[0]
def score(c, b):
    """score of the child c of the box b"""
    if c.sc is not None and not getattr(c, 'tl', False): return c.sc
    t_ = 26. if getattr(c, 'tl', False) else 0.
    if getattr(b, 'fs', None) == c.fs: return 20. + t_ - 3 * (math.log2(max(c.l1, 1e-30)) - math.log2(max(b.l1, 1e-30)))
    if getattr(b, 'fs', None) is None or c.fs < b.fs: return 12. + t_ - min(4., max(0., math.log2(max(c.rat, 1e-3)))) if hasattr(c, 'rat') else 10. + t_
    return 30. + t_ - min(4., max(0., math.log2(max(getattr(c, 'rat', 1.), 1e-3))))
def setw(W):
    global KS, K, O
    if _W[0] != W: KS = G.kits(64, W); K = KS[DEG]; O = G.C.rops(K); _W[0] = W
def one(l):
    o = json.loads(l); setw(int(o['kit']['W'])); lf = o['mylift']; sgn = 1 if lf == 'A' else -1; t0 = time.process_time(); rec = {c: o[c] for c in ('id', 'chart', 'box', 'seed', 'radii', 'orders', 'kit') if c in o}; rec['cls'] = 'mix1'; rec.setdefault('id', o['lean'][2]); hd = dict(constant=o['lean'][1] + '.' + o['lean'][2], lift=lf, cls=o.get('stop', ['', '', '?'])[2]); lv = []; op = []; n = 0; why = collections.Counter(); st = [([], None)]
    while st:
        p, b = st.pop()
        if time.process_time() - t0 > float(ARG[4]): op.append((len(p), 'time', 1 + len(st))); break
        try:
            if b is None: b = Box(rec, p, sgn); n += 1
            if b.kind: lv.append(b); continue
            why[b.why] += 1
            if len(p) >= int(ARG[3]): op.append((len(p), b.why, round(float(b.sc if b.sc is not None else -1), 1), ''.join('%d%d' % tuple(q) for q in p)))
            else:
                best = None
                for ax in range(3):
                    ch = [Box(rec, p + [[ax, k]], sgn) for k in (0, 1)]; n += 2; fr = 1. if b.share is None else min(1., b.share[ax] / .15); sc = sum(score(c, b) if c.kind is None else 100. * fr for c in ch) - 4 * sum(1 for q in p if q[0] == ax) * (sum(c.up > 0 for c in ch) > 0) - 60. * (1 - fr)
                    if best is None or sc > best[0]: best = (sc, ch)
                    if all(c.kind for c in ch): break
                st += [(c.path, c) for c in reversed(best[1])]
        except Exception as e: op.append((len(p), 'ERROR %r' % e)); break
        if len(op) >= 4: break
    q = dict(hd, ok=not op, nz=sum(1 for b in lv if b.kind == 'z'), nm=sum(1 for b in lv if b.kind == 'm'), boxes=n, up=max([b.up for b in lv] + [0]), segs=sum(b.segs for b in lv if b.kind == 'z'), runs=sum(b.nrun for b in lv if b.kind == 'z'), op=op, why=why.most_common(6))
    if not op:
        try: t1 = time.process_time(); lv = joined(rec, sgn, lv, t1 + float(os.environ.get('DZ_JOIN', 120))); q['tjoin'] = round(time.process_time() - t1, 1); q['parts'] = parts(rec, sgn, lv)
        except Exception as e: q.update(ok=False, op=[('PARTS', repr(e))])
        else: q['nz'] = sum(1 for p in q['parts'] for x in p['leaves'] if x.startswith('.dz')); q['nm'] = sum(len(p['leaves']) for p in q['parts']) - q['nz']
    m = o['lean']; q.update(cert=o['id'], claims=o.get('claims'), module=m[0], W=int(o['kit']['W']), K=DEG, n=0, chart=o.get('chart'), sec=round(time.process_time() - t0, 1)); return q
def close(rec, sgn, p, lim, dm=6):
    """leaves over the box p on records of at most lim halvings"""
    b = Box(rec, p, sgn, None, lim)
    if b.kind: return [b]
    if dm == 0: return None
    best = None
    for ax in range(3):
        ch = [Box(rec, p + [[ax, k]], sgn, None, lim) for k in (0, 1)]; sc = sum(100. if c.kind else score(c, b) for c in ch)
        if best is None or sc > best[0]: best = (sc, ax)
    a = close(rec, sgn, p + [[best[1], 0]], lim, dm - 1); c = a and close(rec, sgn, p + [[best[1], 1]], lim, dm - 1); return a + c if c else None
def joined(rec, sgn, lv, until):
    """leaves moved to the record of a larger box, from below upwards, as long as every leaf of the box closes on that record"""
    key = lambda p: tuple(tuple(q) for q in p)
    def go(p, L):
        if len(L) == 1 and len(L[0].path) == len(p): return L
        ax = L[0].path[len(p)][0]; a = [go(p + ((ax, k),), [b for b in L if b.path[len(p)][1] == k]) for k in (0, 1)]; L = a[0] + a[1]
        if time.process_time() > until or any(b.path[:len(b.path) - b.up] != [list(q) for q in p + ((ax, k),)] for k in (0, 1) for b in a[k]): return L          # only when both halves are one part each
        if not hasattr(go, 'n'): go.n = 0
        r = ask(rec, [[list(q) for q in p]])[0] if p else True
        if r is None: return L
        out = []
        for b in L:
            c = Box(rec, b.path, sgn, None, len(p))
            if c.kind is None: return L
            out.append(c)
        return out
    return go((), lv)
def parts(rec, sgn, lv):
    """one part for every record; a leaf on the record of an ancestor pulls all leaves of that ancestor onto it"""
    key = lambda p: tuple(tuple(q) for q in p); base = lambda b: key(b.path[:len(b.path) - b.up]); todo = {}
    for b in lv: todo.setdefault(base(b), []).append(b)
    roots = [p for p in todo if not any(p[:len(q)] == q and p != q for q in todo)]; out = []
    for r in sorted(roots):
        L = [b for b in lv if key(b.path)[:len(r)] == r]; M = []
        for b in L:
            if base(b) == r: M.append(b); continue
            x = close(rec, sgn, [list(q) for q in b.path], len(r))
            if x is None: raise RuntimeError('part %s: leaf %s does not close on the record of the part' % (r, b.path))
            M += x
        c = M[0].rec; pt = [[tuple(q) for q in b.path[len(r):]] for b in M]
        def tree(ps):
            if len(ps) == 1 and not ps[0]: return '.leaf'
            ax = ps[0][0][0]; assert all(q and q[0][0] == ax for q in ps); return '(.node %d %s %s)' % (ax, tree([q[1:] for q in ps if q[0][1] == 0]), tree([q[1:] for q in ps if q[0][1] == 1]))
        out.append(dict(path=[list(q) for q in r], rec=dict(box=dict(pc=c['pc'], h=c['h']), seed=dict(x0=c['x0'], Y0=c['y0']), radii=dict(rR=c['rR'], rI=c['rI'])), tree=tree(pt), leaves=[b.tx for b in M]))
    return out
if __name__ == '__main__':
    from multiprocessing import get_context
    L = []; RS = []; seen = set()
    if os.path.exists(ARG[2]):
        for l in open(ARG[2]):
            try: r = json.loads(l); seen.add((r['constant'], r['lift']))
            except Exception: pass
    for f in ARG[1].split(','):
        for l in open(f):
            if not l.strip(): continue
            o = json.loads(l); c = o['lean'][1] + '.' + o['lean'][2]; w = [o['mylift']] if 'mylift' in o else sorted(o['want_lifts']) if o.get('want_lifts') else [x for x in 'AB' if x in o['lifts']]
            for lf in w:
                if (c, lf) in seen: continue
                seen.add((c, lf)); z = o['want_lifts'][lf] if isinstance(o.get('want_lifts'), dict) else ''; L.append(json.dumps(dict(o, mylift=lf, stop=o.get('stop') or [c, lf, str(z)[:12] or '?'])))
    with get_context('fork').Pool(int(ARG[5])) as p, open(ARG[2], 'a') as g:
        for r in p.imap_unordered(one, L): g.write(json.dumps(r) + '\n'); g.flush(); RS.append(r); print(r['constant'], r['lift'], 'class', r['cls'], 'OK' if r['ok'] else 'OPEN', {k: r[k] for k in ('nz', 'nm', 'runs', 'boxes', 'up', 'segs', 'sec')}, r['op'][:2], r['why'][:4], flush=True)
    for c in sorted({r['cls'] for r in RS}): print('CLASS', c, 'closed', sum(1 for r in RS if r['cls'] == c and r['ok']), 'of', sum(1 for r in RS if r['cls'] == c), sorted((r['nz'], r['nm']) for r in RS if r['cls'] == c and r['ok']))
