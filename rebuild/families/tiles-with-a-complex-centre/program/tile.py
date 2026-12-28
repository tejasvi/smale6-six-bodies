"""tile.py KIND I J RHO2 --h H --dm1 D1 --dm2 D2 --sre SR --sim SI --lean TAG --ldir DIR: the Lean files of one tile MmzT_<TAG> (called by make.py).
KIND: a1, b1, ab (which two bodies meet at s = 0); I, J: numbers of the mass box; H: half width of the masses, D1, D2: distance of their centre from the centre of the box, SR + i SI: centre of the disc of s, all in units of 2^-30; RHO2: square of its radius."""
import math
import os
import sys
import time
import multiprocessing as mpr
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lib'))
import json
import classes as S
import mms_polekill_v1 as PK
from ptm_dsl_v1 import B as Builder
from ptm_pp_gen_v1 import krawczyk_radii, tube_check_models
R, KL, PA, G, A, SH = (S.R, S.KL, S.PA, S.G, S.A, S.SH)
E = S.ONE
LADDER = [(24, 4, 14), (20, 6, 18), (14, 6, 28), (8, 6, 34)]

def cst(a, b=0):
    return (a, b, abs(a) + abs(b), 0)

def shp_round(sysm, cos, Yc, test, ladder=LADDER):
    ly, n = (G['ly'], sysm.n)
    ms, cum = G['mono']
    why = 'residual'
    for cE, yT, yK in ladder:
        cc = [S.rnd_abs_c(c, cE) for c in cos]
        yy = [[S.rnd_rel_c(c, yT, yK) for c in row] for row in Yc]
        rcx = [S.enc_dict(ms, cum, d) for pq in cc for d in pq]
        rcy = [S.enc_dict(ms, cum, d) for row in yy for pq in row for d in pq]
        if any((v % 256 + (v >> 8) % 256 > 170 for v in rcx + rcy)):
            why = 'fit'
            continue
        rs = SH.resid(sysm, cc, yy, S.pins_of)
        if rs is None:
            continue
        cenD = [(ly.pack(p), ly.pack(q)) for p, q in cc]
        Ym = [[R.cm_mk(ly, ly.pack(p), ly.pack(q))[0] for p, q in row] for row in yy]
        r = SH.radii(ly, sysm, cenD, Ym, G['pins'], rs)
        if r is None:
            why = 'radii'
            continue
        for fac in (1.5, 1.2, 1.04):
            rad = [int(v * fac) + 64 for v in r[0]]
            _, _, Bm = tube_check_models(ly, sysm, cenD, Ym, G['pins'], rad)
            if not all(((rs[i] + 4) * E + sum(((Bm[i][k] + 2) * rad[k] for k in range(n))) < rad[i] * E for i in range(n))):
                continue
            F = [R.cm_adde(R.cm_mk(ly, *p)[0], v) for p, v in zip(cenD, rad)]
            dat, why = test(F)
            if dat is not None:
                dat.update(rec_c=[S.lean_nat(v) for v in rcx], rec_y=[S.lean_nat(v) for v in rcy], rad=rad, rnd=(cE, yT, yK, fac), brow=r[1], rs=max(rs) / E, mr=max(rad) / E)
                return (dat, '')
    return (None, why)

def pol_test(g):

    def test(F):
        ly = G['ly']
        l1 = KL.lo_best(ly, F[1])
        if l1 <= 0 or not KL.lo_ok(ly, F[1], l1):
            return (None, 'y')
        pr, KO = G['POL'][g]
        res, okp = R.eval_prog(ly, pr, F, G['pins'], [])
        o = [R.node_at(res, k) for k in KO]
        if not okp or not all((v[2] < ly.HALF for v in o)):
            return (None, 'HALF')
        l = KL.lo_best(ly, o[1])
        if l <= 0 or not KL.lo_ok(ly, o[1], l) or KL.hiv(ly, o[0]) > l:
            return (None, 'pole kill %.3f' % (1 - KL.hiv(ly, o[0]) / max(l, 1)))
        dsc = []
        for f in F + [o[2]]:
            c0 = tuple((KL.dig0(ly, f[m]) + (1 << 29) >> 30 << 30 for m in (0, 1)))
            df = R.cm_sub(f, cst(*c0))
            if not df[2] < ly.HALF:
                return (None, 'HALF disc')
            dsc.append((c0[0], c0[1], (KL.hiv(ly, df) >> 30) + 1 << 30))
        return (dict(lo=[1, l1], l=[l], d=dsc[:5], dx=dsc[5]), '')
    return test

def pln_round(r, test):
    ly, sysm = (G['ly'], G['SYS'][r['g']])
    ms, cum = G['mono']
    why = 'radii'
    for cE, yT, yK in [(24, 2, 12), (24, 3, 14), (22, 4, 16), (18, 6, 20)]:
        cc = [S.rnd_abs_c(c, cE) for c in r['cos']]
        yy = [[S.rnd_rel_c(c, yT, yK) for c in row] for row in r['Yc']]
        cenD = [(ly.pack(p), ly.pack(q)) for p, q in cc]
        Ym = [[R.cm_mk(ly, ly.pack(p), ly.pack(q))[0] for p, q in row] for row in yy]
        ok, rad, _, Bm, _ = krawczyk_radii(ly, sysm, cenD, Ym, G['pins'], [int(v) for v in r['rad']])
        if not ok:
            continue
        for fac in (1.5, 1.2, 1.05):
            r2 = [int(v * fac) + 64 for v in rad]
            if not tube_check_models(ly, sysm, cenD, Ym, G['pins'], r2)[0]:
                continue
            dat, why = test([R.cm_adde(R.cm_mk(ly, *p)[0], v) for p, v in zip(cenD, r2)])
            if dat is not None:
                dat.update(rec_c=[S.lean_nat(S.enc_dict(ms, cum, d)) for pq in cc for d in pq], rec_y=[S.lean_nat(S.enc_dict(ms, cum, d)) for row in yy for pq in row for d in pq], rad=r2, rnd=(cE, yT, yK, fac))
                return (dat, '')
    return (None, why)

def cls_test(g):

    def test(F):
        ly = G['ly']
        lo = [KL.lo_best(ly, F[i]) for i in (0, 1)]
        if min(lo) <= 0 or not all((KL.lo_ok(ly, F[i], lo[i]) for i in (0, 1))):
            return (None, 'zero')
        prog, KO = G['KS'][g]
        res, okp = R.eval_prog(ly, prog, F, G['pins'], [])
        o = [R.node_at(res, k) for k in KO]
        if not okp or not all((v[2] < ly.HALF for v in o)):
            return (None, 'HALF')
        H = lambda i: KL.hiv(ly, o[i])
        Lb = lambda i: KL.lo_best(ly, o[i])
        if g == 0:
            l = [Lb(0), Lb(1), Lb(4)]
            good = min(l) > 0 and all((KL.lo_ok(ly, o[i], v) for i, v in zip((0, 1, 4), l))) and (H(2) <= l[0]) and (H(3) ** 3 * 2 ** 360 <= 1000 * (lo[0] ** 3 * lo[1] ** 3 * l[1] * l[0] ** 2))
        elif g in (1, 2):
            l = [Lb(1)]
            good = l[0] > 0 and KL.lo_ok(ly, o[1], l[0]) and (H(0) <= l[0])
        else:
            l = [Lb(1)]
            good = KL.lo_ok(ly, o[1], l[0]) and H(0) < 9 * l[0]
        if not good:
            return (None, 'kill')
        dsc = []
        for f in F + [o[2] if g in (1, 2) else F[0]]:
            c0 = tuple((KL.dig0(ly, f[m]) + (1 << 29) >> 30 << 30 for m in (0, 1)))
            df = R.cm_sub(f, cst(*c0))
            if not df[2] < ly.HALF:
                return (None, 'HALF disc')
            dsc.append((c0[0], c0[1], (KL.hiv(ly, df) >> 30) + 1 << 30))
        return (dict(lo=lo, l=l, d=dsc[:5], dx=dsc[5]), '')
    return test

def work(k):
    t0 = time.time()
    r = S.one(k)
    out = dict(name='r%d' % k, g=r['g'], cls=k)
    if r['ok'] and r['g'] in (1, 2) and (not (r['nz'] and r['kill'])):
        x, why = pln_round(r, pol_test(r['g']))
        if x is None:
            out.update(fail='pole class: ' + why, sec=time.time() - t0)
        else:
            out.update(x, typ='q', sec=time.time() - t0)
        return out
    if not r['ok'] or not r['nz'] or (not r['kill']):
        out.update(fail=r.get('reason') or ('zero' if not r.get('nz') else 'kill'), sec=time.time() - t0)
        return out
    if not r['sharp']:
        x = S.rounded(r)
        if not x.get('fail'):
            out.update(x, typ='p', sec=time.time() - t0)
            return out
    x, why = shp_round(G['SYS'][r['g']], r['cos'], r['Yc'], cls_test(r['g']))
    if x is None:
        out.update(fail='rounding: ' + why, sec=time.time() - t0)
    else:
        out.update(x, typ='s', sec=time.time() - t0)
    return out

def up1(q):
    return abs(q[0]) + abs(q[1]) + q[2]

def big(rs, q, H):
    v = (q[2] << 30) + rs * H
    return v * v < q[0] ** 2 + q[1] ** 2 << 60

def sizex(rs, p, q):
    if p['g'] == 0 and q['g'] in (3, 4):
        return rs * up1(p['d'][2]) * up1(q['d'][2]) < 1 << 150
    if p['g'] == 3 and q['g'] == 4:
        return big(rs, q['d'][3], up1(p['d'][3])) or big(rs, p['d'][4], up1(q['d'][4]))
    return False

def sep2(rs, p, q):
    return S.sep_int(p, q) or (p['g'] != q['g'] and (sizex(rs, p, q) or sizex(rs, q, p)))

def ztile():
    sr, si, rq = (A.sre, A.sim, G['rq'])
    L = math.isqrt(sr * sr + si * si)
    rnd = lambda v: v + (1 << 29) >> 30
    er, ei = (rnd(sr * sr - si * si), rnd(2 * sr * si))
    Er = abs((er << 30) - (sr * sr - si * si)) + abs((ei << 30) - 2 * sr * si)
    r = rq * (2 * L - rq) - Er >> 30
    assert 0 < rq <= L and r > 0 and (L * L <= sr * sr + si * si) and ((r << 30) + Er <= rq * (2 * L - rq))
    return dict(kind={'a1': 1, 'b1': 2, 'ab': 3}[A.kind], m1c=S.M1Q, m2c=S.M2Q, hq=A.h, Tc=1 << 29, dT=1 << 29, er=er, ei=ei, r=r, sr=sr, si=si, rq=rq, L=L, E=Er)

def emitz(tag, res):
    il, nl = (S.ilit, S.nlit)
    os.makedirs(A.ldir, exist_ok=True)
    kd, ns, Z = ('.' + A.kind, 'MmzD_' + tag, ztile())
    head = ['set_option autoImplicit false', 'set_option maxHeartbeats 0', '']
    opn = ['namespace %s' % ns, '', 'open PTM PTMF3Leaf MmSpec MmF3Z', '', 'noncomputable section', '']
    pk = lambda recs: '[' + ',\n  '.join(recs) + ']'
    ds = lambda q: '(%s, %s, %s)' % (il(q[0]), il(q[1]), nl(q[2]))
    ls = lambda v: '[%s]' % ', '.join((nl(x) for x in v))
    assert all((x['typ'] in 'psq' for x in res)), 'only plain, sharp and pole classes'
    gq = {x['g'] for x in res if x['typ'] == 'q'}
    assert len(gq) <= 1, 'two kinds of pole classes'
    kap = {frozenset(): '.x0', frozenset([1]): '.y0', frozenset([2]): '.inf'}[frozenset(gq)]
    B = ['import MmF3Z.CenZV1', 'import PTMF3Leaf_Pack6_v2', ''] + head + ['/-! Special tile %s with complex centre, box %+d%+d (kind %s): masses %d %d half width %d; s in the disc round (%d, %d) with radius %d, all over 2^30; every T; degree 6 (mmF3a1 mmz_tile_v1.py after mmSpecT2 mms_tile_v6.py). -/' % (tag, A.i, A.j, A.kind, S.M1Q, S.M2Q, A.h, A.sre, A.sim, G['rq']), ''] + opn
    B += ['/-- the tile: mass box, centre and radius of `s` -/', 'def τz : CTz := ⟨%s, %s, %s, %s, %s, %s⟩' % tuple((il(v) for v in (S.M1Q, S.M2Q, A.h, A.sre, A.sim, G['rq']))), '']
    for x in res:
        B.append('def %s : ClsR := ⟨.%s, [%s], %s⟩' % (x['name'], S.GR[x['g']], ', '.join((ds(q) for q in x['d'])), ds(x['dx'])))
    B += ['', '/-- the records with their counts -/', 'def Rs : List (ClsR × ℕ) := [%s]' % ', '.join(('(%s, 1)' % x['name'] for x in res)), '', 'end', '', 'end %s' % ns, '']
    files, mods = ({'MmzT_%s_base' % tag: B}, [res[q:q + A.batch] for q in range(0, len(res), A.batch)])
    CK = {'p': 'clsOKPz', 's': 'clsOKSz', 'q': 'clsOKQz'}
    for j, part in enumerate(mods):
        L = ['import MmzT_%s_base' % tag, ''] + head + ['/-! Classes %s. -/' % ', '.join((x['name'] for x in part)), ''] + opn
        for x in part:
            n = x['name']
            L += ['def h_%s : ClsX := ⟨%s, %s,\n  %s, %s, %s, %s⟩' % (n, pk(x['rec_c']), ls(x['rad']), pk(x['rec_y']), nl(x['lo'][0]), nl(x['lo'][1]), ls(x['l'])), '', 'theorem c_%s : %s %s τz %s h_%s = true := by decide +kernel' % (n, CK[x['typ']], kd, n, n), '']
        files['MmzT_%s_x%d' % (tag, j)] = L + ['end', '', 'end %s' % ns, ''] + ['#print axioms %s.c_%s' % (ns, x['name']) for x in part] + ['']
    M = ['import MmzT_%s_x%d' % (tag, j) for j in range(len(mods))] + [''] + head + ['/-! The special tile %s: all pairs apart, 120 classes, the tile is closed. -/' % tag, ''] + opn
    M += ['theorem sep : pairAll2 (CTz.sup τz) (Rs.map Prod.fst) = true := by decide +kernel', '', 'theorem pos : posZ τz = true := by decide +kernel', '', 'set_option maxRecDepth 200000 in', 'theorem cls : ∀ Kl Kh : ℝ, ∀ i < Rs.length, UCertZ %s %s τz Kl Kh (Rs.getD i default).1 (Rs.getD i default).2 := by' % (kap, kd), '  intro Kl Kh i hi', '  have hi2 : i < %d := hi' % len(res), '  clear hi', '  interval_cases i']
    for x in res:
        n = x['name']
        M += ['  · have h : UCertZ %s %s τz Kl Kh %s 1 := @ucertZ_of_%s %s %s τz Kl Kh pos %s h_%s %sc_%s' % (kap, kd, n, {'p': 'pln', 's': 'shp', 'q': 'pol'}[x['typ']], kap, kd, n, n, 'rfl ' if x['typ'] == 'q' else '', n), '    exact @h']
    f = [Z[k] for k in ('kind', 'm1c', 'm2c', 'hq', 'Tc', 'dT', 'er', 'ei', 'r')]
    M += ['', '/-- the special tile: `|a - 1 - e| ≤ r`, `e = %.6f %+.6f i`, `r = %.6f`, every `T` -/' % (Z['er'] / S.Q30, Z['ei'] / S.Q30, Z['r'] / S.Q30), 'def σ : MmSpecZ.STileZ := ⟨%s⟩' % ', '.join((str(v) if q in (0, 8) else il(v) for q, v in enumerate(f))), '', '/-- **no MM lead point lies in the tile** -/', 'theorem closed : MmSpecZ.SClosedZ σ :=', '  sclosedZ_of %s %s (m1c := %d) (m2c := %d) (hq := %d) (sr := %s) (si := %s) (rq := %d) (Tc := %d) (dT := %d) (er := %s) (ei := %s) (r := %d) (L := %d) (E := %d)' % (kap, kd, S.M1Q, S.M2Q, A.h, il(A.sre), il(A.sim), G['rq'], Z['Tc'], Z['dT'], il(Z['er']), il(Z['ei']), Z['r'], Z['L'], Z['E']), '    (by decide +kernel) (Rs := Rs) cls sep (by decide +kernel)', '', 'end', '', 'end %s' % ns, '', '#print axioms %s.closed' % ns, '']
    files['MmzT_%s' % tag] = M
    size = 0
    for nm, L in files.items():
        t = '\n'.join(L)
        size += len(t.encode())
        with open(os.path.join(A.ldir, nm + '.lean'), 'w') as fh:
            fh.write(t)
    print('LEAN TEXT %s: %d modules, %.2f MB, in %s' % (tag, len(files), size / 1000000.0, A.ldir), flush=True)

def main():
    t0 = time.time()
    A.lean = A.lean or ''
    want_text = bool(A.lean)
    A.lean = A.lean or 'x'
    S.setup()
    assert A.sre or A.sim, 'the centre of the disc is not zero'
    G['sup'] = abs(A.sre) + abs(A.sim) + G['rq']
    G['r3q'] = -(-G['sup'] ** 3 >> 30)
    G['mono'] = S.mono(G['ly'])
    G['POL'] = {}
    for g in (1, 2):
        Bk = Builder(E, 5)
        o = PK.polek(Bk, g)
        pr, pos = Bk.emit(o)
        G['POL'][g] = (pr, [pos[v] for v in o])
    jobs = list(range(120))
    print('TILE %s box %+d%+d (dm %d %d) h %d rho2 %.4f: %d classes, prep %.1f s' % (A.kind, A.i, A.j, A.dm1, A.dm2, A.h, A.rho2, len(jobs), time.time() - t0), flush=True)
    if A.procs == 1:
        res = [work(jb) for jb in jobs]
    else:
        with mpr.get_context('fork').Pool(A.procs) as pool:
            res = pool.map(work, jobs, chunksize=1)
    bad = [x for x in res if x.get('fail')]
    for x in bad[:8]:
        print('   FAIL %s: %s' % (x['name'], x['fail']))
    good = [x for x in res if not x.get('fail')]
    rs = G['sup']
    pairs = [(p['name'], q['name']) for a, p in enumerate(good) for q in good[a + 1:] if not sep2(rs, p, q)]
    ty = {t: sum((1 for x in good if x['typ'] == t)) for t in 'psq'}
    closes = not bad and (not pairs) and len(good) == 120
    print('TILE RESULT %s %s %+d%+d dm %d %d h %d rho2 %.4f: plain %d, sharp %d, pole %d, failed %d, pairs bad %d %s, CPU %.0f s, wall %.0f s' % ('CLOSES' if closes else 'OPEN', A.kind, A.i, A.j, A.dm1, A.dm2, A.h, A.rho2, ty['p'], ty['s'], ty['q'], len(bad), len(pairs), pairs[:4], sum((x['sec'] for x in res)), time.time() - t0), flush=True)
    print('ZTILE ' + json.dumps(dict(ztile(), closes=bool(closes), pk=sorted({x['g'] for x in good if x['typ'] == 'q'}), box=[A.i, A.j], fails={x['name']: x['fail'][:24] for x in bad}, pairs=len(pairs))), flush=True)
    if want_text:
        assert closes, 'the tile does not close: no Lean text'
        emitz(A.lean, res)
main()
