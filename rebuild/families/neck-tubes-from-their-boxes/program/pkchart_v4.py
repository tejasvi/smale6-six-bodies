"""input 25; v4 = v3 + exclusion with multiplier polynomials (Lean: PKBR.KillMV1, PKBR.M.leaf_dep): where an atom fails only because the output turns or changes its size; results carry mult, mc (empty / None = plain check); v3 = v2 for layouts of any scale: keys SC (96), slot (slot width 256), sq (seeds rounded to 2^-sq, 30); exclusion route KPF of the far kinds GL / GK; from_json): ONE description of a chart (kinds of the present records + short joined programs) and the search on it: certificate of kit PK2 on the chart body of link() AND the exclusion
of the kind on the whole box (exact twin of PTMCore1.killBT); a zero that fails is cut.  Used by all charts (NT, E, H1, H4X, ..).  v2 = v1 + several exclusion programs (variants, tried in order) and half-plane / Im atoms.
Chart(name, mU, mF, FU, OU, FF, OF (rows of the present kinds), FP, FO (short joined rows), exs, D (layout degree), st (setting DC, DY, LR, LM), lean names)
exs = list of dict(var, K0, O0 (exclusion of the kind), KP, KO (joined), DENS (denominators of the seeds), fixed (constant seeds), routes, kindF, leanF, kinds);
route = (name, ge indices that decide, other ge indices, special) with special None, ('KE', out-, out+, first coarse, first fine) or ('imNe', i, j)."""
import json, math, os, sys, time
from fractions import Fraction as Fr
Q = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
for p in (Q + '/pk2kit/pk2py', Q + '/pk2kit/pk2k', Q + '/py'):
    if p not in sys.path: sys.path.insert(0, p)
import numpy as np
import ntc_prog_v1 as NP, pkbr_conv_v1 as PC
import ptmc1_base_v1 as B, ptmc1_rb_v1 as RB, ptmc1_rb_v2 as RB2, ln_ptm_v2 as LN, ln_fastpatch_v1 as FPA
FPA.apply(B, RB, RB2, LN)
import pk2fast_v3 as PF, pk2_gen_v7 as G
WMAX = .69; MINMARG = .02
KE_C = [(int(round((1 << 20) * math.cos(math.radians(8 * k)))), -int(round((1 << 20) * math.sin(math.radians(8 * k))))) for k in range(-11, 12)]
KE_F = [(int(round((1 << 20) * math.cos(math.radians(0.5 * m)))), -int(round((1 << 20) * math.sin(math.radians(0.5 * m))))) for m in range(-8, 8)]


class Chart:
    def __init__(s, **k):
        s.st, s.SC, s.slot, s.sq = (6, 3, 8, 6), 96, 256, 30; s.__dict__.update(k); s.st = tuple(s.st); s.N0 = s.mU + s.mF; LN.set_sc(s.SC); s.ly = B.Lay(3, s.D, s.SC, s.slot); s.bU, s.oU, s.NU = NP.link(s.FU, s.OU, s.mU, s.SC); s.bJ, s.oJ, s.NJ = NP.link(s.FP, s.FO, s.N0, s.SC); s.ts = PC.monos(s.st[0]); s.KU = s.KJ = None
        for e in s.exs: e.setdefault('fixed', {}); e['stg'] = stages(e)

    def kernels(s):
        def k(body, outB, N, FP, FO, N0):
            G.load_rows = lambda p: type('RM', (), dict(NX=N)); G.chart_body = lambda rm, n: (body, outB)
            K = PF.Kernel('ptm', *s.st); K.ptm = dict(FP=[list(n) for n in FP], FO=list(FO), N0=N0); return K
        s.KU, s.KJ = k(s.bU, s.oU, s.NU, s.FU, s.OU, s.mU), k(s.bJ, s.oJ, s.NJ, s.FP, s.FO, s.N0); return s


def cert(K, pb, Hb, xz):
    """passing certificate with ratio inner / outer below WMAX: (dict or None, worst, rho, centre)"""
    xz, rr = K.zero(pb, xz)
    if not rr < 1e-9: return None, float('inf'), None, xz
    R = K.cell(pb, Hb, xz, certout=True)
    if R['rc'] != 0: return None, R.get('worst', float('inf')), R.get('rho'), xz
    c = R['cert']; A = K.normA(R['d']); best = None
    for t in (1, 1.4, 2, 2.8, 4):
        rn = [int(np.ceil(t * r)) for r in c['radN']]; Bm = K.normB(R['d'], rn)
        if Bm is None: continue
        ok, w, rin = K.test(A, Bm, rn)
        if ok and (best is None or w < best[0]): best = (w, rn, rin)
        if ok and w < WMAX: break
    if best is None or best[0] >= .7071: return None, best[0] if best else float('inf'), R['rho'], xz
    c['radN'], c['rinN'], c['worst'] = best[1], best[2], best[0]
    c['pcs'] = [q if len(q) == 2 else [[[0, 0, 0], 0]] + q for q in c['pcs']]          # centre 0: the constant term written out (PKBR.formB)
    return c, best[0], R['rho'], xz


def cert_root(K, pb, Hb, xz):
    """root certificate with a WIDE room: the largest outer radii that make the inner radii at most a quarter larger (the root part of every zero of the box must lie in this room, PKBR.inclB)"""
    xz, rr = K.zero(pb, xz)
    if not rr < 1e-9: return None, float('inf'), None, xz
    R = K.cell(pb, Hb, xz, certout=True)
    if R['rc'] != 0: return None, R.get('worst', float('inf')), R.get('rho'), xz
    c = R['cert']; A = K.normA(R['d']); L = []
    for t in (1, 1.4, 2, 2.8, 4, 5.6, 8, 11, 16):
        rn = [int(np.ceil(t * r)) for r in c['radN']]; Bm = K.normB(R['d'], rn)
        if Bm is None: continue
        ok, w, rin = K.test(A, Bm, rn)
        if ok and w < .7071: L.append((t, w, rn, rin))
    if not L: return None, R.get('worst', float('inf')), R['rho'], xz
    m = min(max(q[3]) for q in L); best = [q for q in L if max(q[3]) <= 1.25 * m][-1]
    c['radN'], c['rinN'], c['worst'], c['room_t'] = best[2], best[3], best[1], best[0]
    c['pcs'] = [q if len(q) == 2 else [[[0, 0, 0], 0]] + q for q in c['pcs']]
    return c, best[1], R['rho'], xz


def scl(ch): return 2 ** max(0, ch.SC - 64), 2 ** max(0, 64 - ch.SC)


def rnd(d, sh, sl): m = (abs(d) * sh + sl // 2) // sl; return -m if d < 0 else m          # PKBR.R.digR (for SC >= 64 exact)


def radii(ch, C):
    """radii and rooms at the scale of the layout: |inner rectangle| (+ the rounding of the centre), min(outer) (- the rounding)"""
    N = C['N']; sh, sl = scl(ch); X = [sum(abs(rnd(d, sh, sl) * sl - d * sh) for dd in q for d in dd) for q in PC.digits(C)]
    r = [-(-(X[j] + PC.isqrt_up((int(C['rinN'][j]) * sh) ** 2 + (int(C['rinN'][N + j]) * sh) ** 2)) // sl) + (2 if sl > 1 else 0) for j in range(N)]; o = [(min(int(C['radN'][j]), int(C['radN'][N + j])) * sh - X[j]) // sl - (2 if sl > 1 else 0) for j in range(N)]; return r, o


def cens(ch, C):
    """packed centres at 2^SC of all unknowns (rounded as PKBR.R.cenW does)"""
    D1, s = 2 * ch.ly.d + 1, ch.ly.s; sh, sl = scl(ch)
    return [tuple(sum(rnd(c, sh, sl) << (s * (t[0] + t[1] * D1 + t[2] * D1 * D1)) for t, c in zip(ch.ts, d) if c) for d in dd) for dd in PC.digits(C)]


def lo(ly, x):
    a, b = abs(B.dig0(ly, x[0])), abs(B.dig0(ly, x[1])); return math.isqrt(a * a + b * b) - (B.nsub(B.l1N(ly, x[0]) + B.l1N(ly, x[1]), a + b) + x[3])


def stages(e):
    """seeds by dependence: lists of seed numbers whose denominators use only seeds of earlier lists"""
    dep = []
    for nd in e['KP']:
        t = nd[0]; g = lambda x: dep[len(dep) - x]
        dep.append(frozenset() if t in ('fv', 'pv', 'cst') else g(nd[1]) | g(nd[2]) if t in ('add', 'sub', 'mul') else g(nd[2]) if t == 'smul' else (g(nd[1]) | {nd[2]}) if t == 'rcp' else g(nd[1]))
    todo = [k for k in range(len(e['DENS'])) if k not in e['fixed']]; done = set(e['fixed']); out = []
    while todo:
        st = [k for k in todo if dep[e['DENS'][k]] <= done]; assert st; out.append(st); done |= set(st); todo = [k for k in todo if k not in st]
    return out


def special(ly, ou, sp):
    """atoms of a special route or None"""
    if sp[0] == 'KPF':
        # far kinds: outputs M5, N, L, tlo, thi; the ge atoms of the nz outputs are added by the caller
        M5, N, L, tl, th = sp[1:6]; o = lambda k: ('out', k); sq = lambda k: ('mul', o(k), ('conj', o(k))); ok = lambda a: RB2.kaB(ly, ou, a)
        def lob(x):
            if x[2] >= ly.HALF: return 0
            l = lo(ly, x)
            while l > 0 and not B.loOk(ly, x, l): l -= 1
            return max(l, 0)
        if ok(('imNe', o(M5))): return [('imNe', o(M5))]
        l = lob(ou[L]); a = ('ltQ', o(N), o(L), 9, 1, l)
        if l and ok(a): return [a]
        a = ('imNe', ('mul', o(N), ('conj', o(L))))
        if ok(a): return [a]
        l = lob(ou[N]); a, b, c = ('ltQ', o(L), o(N), 1, 11, l), ('reNeg', o(tl)), ('reNeg', o(th))
        if l and ok(a) and ok(b) and ok(c): return [a, b, c]
        a = ('reNegS', ('mul', o(M5), ('mul', o(N), ('conj', o(L)))))
        if ok(a): return [a]
        yN, gN = RB.keval(ly, ou, sq(N)); yL, gL = RB.keval(ly, ou, sq(L)); lL, lN = lob(yL) if gL else 0, lob(yN) if gN else 0
        if gN and lL:
            a = ('ltQ', sq(N), sq(L), 81, 1, lL)
            if ok(a): return [a]
        if gN and gL and lN and ok(b) and ok(c):
            l1, l2, one = lob(ou[tl]), lob(ou[th]), 1 << ly.SC
            if l1 and l2:
                tlo, thb = Fr(3 * one + l1, 4 * one), Fr(4 * one - l2, 3 * one)
                if 0 < tlo <= 1 and thb * tlo <= 1:
                    kap = 1 + (tlo + 1 / tlo) ** 3; K = Fr(-((-kap.numerator * 1024) // kap.denominator), 1024); a = ('ltQ', sq(L), sq(N), K.denominator ** 2, K.numerator ** 2, lN); g1, g2 = ('ge', o(tl), l1), ('ge', o(th), l2)
                    if ok(a) and ok(g1) and ok(g2): return [a, b, c, g1, g2]
        return None
    if sp[0] == 'reNegS':
        # one of the outputs sp[1:] has negative real part on the whole box (strict)
        for i in sp[1:]:
            if RB2.kaB(ly, ou, ('reNegS', ('out', i))): return [('reNegS', ('out', i))]
        return None
    if sp[0] == 'imNe':
        for a in (('imNe', ('mul', ('out', sp[1]), ('conj', ('out', sp[2])))), ('imNe', ('conj', ('mul', ('out', sp[1]), ('conj', ('out', sp[2])))))):
            if RB2.kaB(ly, ou, a): return [a]
        return None
    if sp[0] == 'KRC':
        # corner form 2 K3red = lam^6 A + d B: A and B in one half plane (A in the closed one): reNeg(C A), reNegS(C B), C = coarse x fine of the whole circle
        out = []; an = lambda q: math.degrees(math.atan2(B.dig0(ly, q[1]), B.dig0(ly, q[0])))
        for oa, ob in (sp[1:3], sp[3:5]):
            a, b = an(ou[oa]), an(ou[ob]); d = ((b - a) + 180) % 360 - 180; th0 = a + d / 2 - 180; cand = sorted(((8 * k + .5 * (m - 8), k, m) for k in range(45) for m in range(16)), key=lambda x: abs((x[0] - th0 + 180) % 360 - 180)); f = None
            for th, k, m in cand[:7] + cand[7:300:9]:
                C_ = ('mul', ('out', sp[5] + k), ('out', sp[6] + m)); q = [('reNeg', ('mul', C_, ('out', oa))), ('reNegS', ('mul', C_, ('out', ob)))]
                if RB2.kaB(ly, ou, q[0]) and RB2.kaB(ly, ou, q[1]): f = q; break
            if f is None: return None
            out += f
        return out
    out = []
    for i in sp[1:3]:
        # half plane Re(conj(c) q) < 0 for q = out i, conj(c) = C_k F_m: best direction of the centre value first
        ang = math.degrees(math.atan2(-B.dig0(ly, ou[i][1]), -B.dig0(ly, ou[i][0]))); cand = sorted(((8 * (k - 11) + .5 * (m - 8), k, m) for k in range(23) for m in range(16)), key=lambda x: abs(x[0] - ang)); a = None
        for th, k, m in cand[:200:7] + cand[:7]:
            if abs(th) >= 89.5: continue
            b = ('reNeg', ('mul', ('mul', ('out', sp[3] + k), ('out', sp[4] + m)), ('out', i)))
            if RB2.kaB(ly, ou, b): a = b; break
        if a is None: return None
        out.append(a)
    return out


def excl(ch, cen, rad, ps, degs=(4, 6)):
    """exclusion on the whole box: dict(var number, margin, degree, seeds, route, atoms) or (None, why)"""
    ly = ch.ly; LN.set_sc(ch.SC); cenM, g = B.mkAll(ly, cen); assert g; pts = [B.adde(c, q) for c, q in zip(cenM, rad)]; whys = []
    for iv, e in enumerate(ch.exs):
        best, why = None, ''
        for dg in degs if e['stg'] else degs[:1]:
            sd = [e['fixed'].get(k, (ly.ONE, 0)) for k in range(len(e['DENS']))]
            for st in e['stg']:
                sm, _ = B.mkAll(ly, sd); r0, _ = B.evalP(ly, e['KP'], cenM, ps, sm)
                for k in st: dm = B.nodeAt(r0, e['DENS'][k]); sd[k] = LN.round_pair(ly, LN.inv_newton(ly, LN.trunc_deg(ly, (dm[0], dm[1]), dg), dg), ch.sq)
            sm, _ = B.mkAll(ly, sd); r, g = B.evalP(ly, e['KP'], pts, ps, sm)
            if not g: why = 'seed degree %d too small' % dg; continue
            ou = [B.nodeAt(r, k) for k in e['KO']]; need = sorted({k for rt in e['routes'] for k in rt[1] + rt[2]}); l = {k: lo(ly, ou[k]) for k in need}; rel = lambda k: l[k] / max(1.0, math.hypot(B.dig0(ly, ou[k][0]), B.dig0(ly, ou[k][1])))
            for rn, idx, nz, sp in e['routes']:
                if nz and min(l[k] for k in nz) <= 0: why = 'nz ' + str(['%d %.2f' % (k, rel(k)) for k in nz if l[k] <= 0]); continue
                m = min([rel(k) for k in idx] or [1.0])
                if m <= 0: why = '%s %s' % (rn, ['%.2f' % rel(k) for k in idx]); continue
                at = special(ly, ou, sp) if sp else []
                if at is None: why = rn + ' no direction'; continue
                if best is None or m > best['margin']: best = dict(iv=iv, var=e['var'], margin=m, deg=dg, seeds=list(sd), route=rn, atoms=[('ge', ('out', k), l[k] - (l[k] >> 20)) for k in sorted(idx + nz)] + at)      # 2^-20 below: the root tube of the box may come from another start value
            if best and best['margin'] > MINMARG: return dict(best, mult=[], mc=None)
            # the same exclusion with multipliers
            FV = {}
            def fv(k):
                if k not in FV: FV[k] = fvals(ch, ou[k])
                return FV[k]
            for rn, idx, nz, sp in e['routes']:
                sa = cand_special(ly, ou, fv, sp) if sp else []
                if sa is None: why = (why + ' ' if why else '') + rn + 'm: phase'; continue
                q = with_mult(ch, ou, [('ge', ('out', k), 0) for k in sorted(idx + nz)] + sa)
                if q: return dict(iv=iv, var=e['var'], margin=min([1.0] + [a[2] / max(1.0, math.hypot(B.dig0(ly, ou[a[1][1]][0]), B.dig0(ly, ou[a[1][1]][1]))) for a in q[0] if a[0] == 'ge']), deg=dg, seeds=list(sd), route=rn + 'm', atoms=q[0], mult=q[1], mc=q[2])
                why = (why + ' ' if why else '') + rn + 'm: no multiplier'
        if best: return dict(best, mult=[], mc=None)
        whys.append('%s: %s' % (e['var'], why))
    return None, '; '.join(whys)


GN = 8
_X = np.cos((2 * np.arange(GN) + 1) * np.pi / (2 * GN)); GRID = np.array([(a, b, c) for a in _X for b in _X for c in _X]); _V = {}


def vander(dg):
    if dg not in _V: ts = PC.monos(dg); V = np.array([[g[0] ** t[0] * g[1] ** t[1] * g[2] ** t[2] for t in ts] for g in GRID]); _V[dg] = (ts, np.linalg.pinv(V), V)
    return _V[dg]


def fvals(ch, x):
    """floating point values of an output model (polynomial part) on the grid"""
    ly = ch.ly; D1 = 2 * ly.d + 1; one = 2.0 ** ch.SC; a, b = LN.coeffs(ly, x[0]), LN.coeffs(ly, x[1]); ts = PC.monos(ly.d); V = vander(ly.d)[2]
    return V @ np.array([complex(a.get(t[0] + t[1] * D1 + t[2] * D1 * D1, 0) / one, b.get(t[0] + t[1] * D1 + t[2] * D1 * D1, 0) / one) for t in ts])


def packf(ch, w, dg, q=30):
    """polynomial of degree dg fitted to the values w on the grid, packed with coefficients on the 2^-q grid"""
    ts, PI, V = vander(dg); c = PI @ w; D1 = 2 * ch.ly.d + 1; s = ch.ly.s; q = min(q, ch.SC); r = [0, 0]
    for t, z in zip(ts, c): k = s * (t[0] + t[1] * D1 + t[2] * D1 * D1); r[0] += (int(round(z.real * 2 ** q)) << (ch.SC - q)) << k; r[1] += (int(round(z.imag * 2 ** q)) << (ch.SC - q)) << k
    return tuple(r)


def kev(F, e): return F[e[1]] if e[0] == 'out' else np.conj(kev(F, e[1])) if e[0] == 'conj' else kev(F, e[1]) * kev(F, e[2])


def mult_atom(ch, ou, F, a, j, n, degs=(3, 5)):
    """multiplier for one atom (exact twin of PKBR.kaM): (packed polynomial, (j, m, M), atom) or None.  ou = models of the outputs (list), F = their values on the grid (dict number -> array)"""
    ly = ch.ly; v = kev(F, a[1]); av = np.abs(v)
    if av.min() <= 1e-3 * av.max(): return None
    if a[0] == 'imNe' and not (v.imag.min() * v.imag.max() > 0): return None
    if a[0] in ('reNeg', 'reNegS') and not v.real.max() < 0: return None
    for dg in degs:
        T = packf(ch, np.abs(v).max() / v if a[0] == 'ge' else np.sqrt(av.max() / av) + 0j, dg); cm, g = B.mkAll(ly, [T])
        if not g: continue
        ext = ou + [B.cst(0, 0)] * (n - len(ou)) + cm; e = a[1]; T_ = ('out', n)
        if a[0] == 'ge':
            x, g = RB.keval(ly, ext, ('mul', e, T_)); m = lo(ly, x) if g and x[2] < ly.HALF else 0; M = B.hiV(ly, cm[0])
            if m > 0 and M > 0 and cm[0][2] < ly.HALF and B.loOk(ly, x, m - (m >> 20)): m -= m >> 20; l = (m * ly.ONE) // M; l -= l >> 20; return T, (j, m, M), ('ge', e, l)
        else:
            b = ('imNe' if a[0] == 'imNe' else 'reNegS', ('mul', e, ('mul', T_, ('conj', T_))))
            if RB2.kaB(ly, ext, b): return T, (j, 0, 0), a
    return None


def with_mult(ch, ou, atoms):
    """(atoms, mult, mc): the plain check where it holds, else a multiplier; None when an atom fails"""
    ly = ch.ly; n = len(ou); F, out, mult, mc = {}, [], [], []
    def need(e):
        if e[0] == 'out':
            if e[1] not in F: F[e[1]] = fvals(ch, ou[e[1]])
        else: [need(x) for x in e[1:]]
    for a in atoms:
        if a[0] == 'ge':
            x = ou[a[1][1]]; l = lo(ly, x) if x[2] < ly.HALF else 0
            if l > 0 and l > .02 * math.hypot(B.dig0(ly, x[0]), B.dig0(ly, x[1])): out.append(('ge', a[1], l - (l >> 20))); mc.append(None); continue
        elif RB2.kaB(ly, ou, a): out.append(a); mc.append(None); continue
        need(a[1]); r = mult_atom(ch, ou, F, a, len(mult), n)
        if r is None: return None
        mult.append(r[0]); mc.append(r[1]); out.append(r[2])
    return out, mult, mc


def cand_special(ly, ou, F, sp):
    """atoms of a special route by the values on the grid (for the check with multipliers)"""
    if sp[0] == 'imNe':
        v = F(sp[1]) * np.conj(F(sp[2])); e = ('mul', ('out', sp[1]), ('conj', ('out', sp[2]))); return [('imNe', e)] if v.imag.min() > 0 else [('imNe', ('conj', e))] if v.imag.max() < 0 else None          # the check is one-sided
    if sp[0] == 'reNegS': return next(([('reNegS', ('out', i))] for i in sp[1:] if F(i).real.max() < 0), None)
    if sp[0] == 'KE':
        out = []
        for i in sp[1:3]:
            u = F(i) / np.abs(F(i)); best = max((-(np.exp(1j * np.deg2rad(-th)) * u).real.max(), k, m) for k in range(23) for m in range(16) for th in [8 * (k - 11) + .5 * (m - 8)] if abs(th) < 89.5)
            if best[0] <= .02: return None
            out.append(('reNeg', ('mul', ('mul', ('out', sp[3] + best[1]), ('out', sp[4] + best[2])), ('out', i))))
        return out
    return None


def child(p0, H, ax, side):
    p, h = np.array(p0, float), np.array(H, float); h[ax] /= 2; p[ax] += h[ax] if side else -h[ax]; return p, h


def small(ch, cU, cJ, r, o, rU, oU):
    """the small checks of recUB / recJB in exact integers (rooms, root part inside the room of the root certificate, nonvanishing unknowns): '' or the reason"""
    a, b = cens(ch, cU), cens(ch, cJ); ly = ch.ly
    if any(x > y for x, y in zip(rU[:ch.mU], oU)): return 'root room'
    if any(x > y for x, y in zip(r[ch.mU:ch.N0], o[ch.mU:ch.N0])): return 'room %.2f' % min(y / x for x, y in zip(r, o))
    for j in range(ch.mU):
        d = B.l1N(ly, a[j][0] - b[j][0]) + B.l1N(ly, a[j][1] - b[j][1])
        if d + r[j] > oU[j]: return 'root part %d outside the room: %.2f' % (j, (d + r[j]) / max(oU[j], 1))
    if not RB.nzB(ly, b[ch.mU:ch.N0], r[ch.mU:ch.N0], ch.nzI): return 'a fibre unknown of nzI may vanish'
    return ''


def solve(ch, pb, Hb, x, xu):
    """one zero on one box: dict(U, J, ..) or a reason"""
    cJ, w, rho, x = cert(ch.KJ, pb, Hb, x)
    if cJ is None: return None, ('tube %.3g rho %s' % (w, rho)), x
    cU, wU, _, xu = cert_root(ch.KU, pb, Hb, xu)
    if cU is None: return None, ('root %.3g' % wU), x
    cs, hs = PC.pins(cJ, ch.SC, 0, [0] * 3, [1] * 3); ps = RB.pins(ch.ly, cs, hs); rU, oU = radii(ch, cU); r, o = radii(ch, cJ); room = min(oo / rr for oo, rr in zip(o, r))
    why = small(ch, cU, cJ, r, o, rU, oU)
    if why: return None, 'tube %.2f, small check %s' % (w, why), x
    b = excl(ch, cens(ch, cU)[:ch.mU] + cens(ch, cJ)[ch.mU:ch.N0], rU[:ch.mU] + r[ch.mU:ch.N0], ps)
    if isinstance(b, tuple): return None, 'tube %.2f, exclusion %s' % (w, b[1]), x
    return dict(b, U=cU, J=cJ, worst=w, room=room, cs=cs, hs=hs), 'ok', x


def search(ch, p0, H, x, xu=None, maxd=0, axes=(0, 1, 2), log=None):
    """list of (path, p, h, result or None, reason); a failing box is cut along axes[depth]"""
    todo, out = [('', np.array(p0, float), np.array(H, float), x)], []
    while todo:
        path, p, h, xz = todo.pop(0); t = time.time(); r, why, xz = solve(ch, p, h, xz, xz[:ch.mU] if xu is None else np.concatenate([xz[:ch.mU], xu[ch.mU:]]))
        if log: log('%s %s %s %.2f s' % (path or 'whole', why, '' if r is None else 'worst %.2f %s route %s margin %.2f degree %d room %.2f' % (r['worst'], r['var'], r['route'], r['margin'], r['deg'], r['room']), time.time() - t))
        if r is not None or len(path) // 2 >= maxd: out.append((path, p, h, r, why)); continue
        k = axes[(len(path) // 2) % len(axes)]
        for side in (0, 1): q, g = child(p, h, k, side); todo.append((path + 'xyz'[k] + str(side), q, g, xz))
    return out


def from_json(d, **kw):
    """Chart from a description file (keyword dict; lists for tuples)"""
    if isinstance(d, str): d = json.load(open(d))
    d = dict(d, **kw); tp = lambda P: [tuple(n) for n in P]
    if 's' in d: d['slot'] = d.pop('s')
    for k in ('FU', 'FF', 'FP'): d[k] = tp(d[k])
    ex = []
    for e in d['exs']:
        e = dict(e); e['K0'], e['KP'] = tp(e['K0']), tp(e['KP']); e['fixed'] = {int(k): tuple(v) for k, v in (e.get('fixed') or {}).items()}; e['routes'] = [(r[0], list(r[1]), list(r[2]), tuple(r[3]) if r[3] else None) for r in e['routes']]; ex.append(e)
    d['exs'] = ex; return Chart(**d)
