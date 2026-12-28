import sys
import os
import json
import itertools
from fractions import Fraction
import mpmath as mp
import flint
from flint import acb, acb_poly, arb
BR = sys.argv[1]
EPS_S, A_S, TAU_S = (sys.argv[2], sys.argv[3], sys.argv[4])
OUT = sys.argv[5]
PREC = int(sys.argv[6]) if len(sys.argv) > 6 else 3000
flint.ctx.prec = PREC
mp.mp.dps = max(60, PREC // 4)
FAC = Fraction(101, 100)

def badd(p, q, sq=1):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, acb(0)) + (v if sq == 1 else -v)
    return r

def bmul(p, q):
    r = {}
    for (i1, j1), v1 in p.items():
        for (i2, j2), v2 in q.items():
            k = (i1 + i2, j1 + j2)
            r[k] = r.get(k, acb(0)) + v1 * v2
    return r

def bpow(p, n):
    r = {(0, 0): acb(1)}
    for _ in range(n):
        r = bmul(r, p)
    return r

def bsc(p, c):
    return {k: v * c for k, v in p.items()}

def const(c):
    return {(0, 0): acb(c)}

def to_acb(z):
    z = mp.mpc(z)
    return acb(arb(mp.nstr(mp.re(z), mp.mp.dps)), arb(mp.nstr(mp.im(z), mp.mp.dps)))

def acb_to_mp(a):
    re = a.real.mid()
    im = a.imag.mid()
    return mp.mpc(mp.mpf(re.str(mp.mp.dps, radius=False)), mp.mpf(im.str(mp.mp.dps, radius=False)))

def eliminant(m1, m2, m3, u2, u3):
    X = {(2, 0): acb(1)}
    Y = {(0, 2): acb(1)}
    U2, U3 = (u2 ** 2, u3 ** 2)
    a0t = bsc(badd(const(U2 ** 2), X, -1), m1 * U2 + m2)
    b0t = bsc(badd(const(U3 ** 2), Y, -1), m3)
    g0t = bsc(badd(bsc(Y, U2 ** 2), bsc(X, U3 ** 2), -1), m3)
    D12 = bsc(badd(X, const(U2), -1), U2 - 1)
    D13 = bsc(badd(Y, const(U3), -1), U3 - 1)
    D23 = bsc(badd(bsc(Y, U2), bsc(X, U3), -1), U3 - U2)
    D12_3, D13_3, D23_3 = (bpow(D12, 3), bpow(D13, 3), bpow(D23, 3))
    t1 = bmul(bmul(bpow(a0t, 2), D13_3), D23_3)
    t2 = bmul(bmul(bpow(b0t, 2), D12_3), D23_3)
    t3 = bmul(bmul(bpow(g0t, 2), D12_3), D13_3)
    XY = bmul(X, Y)
    Tt = badd(badd(bsc(bmul(X, t1), U2), bsc(bmul(Y, t2), U3)), bsc(bmul(XY, t3), U2 ** 3 * U3), -1)
    sP = bsc(bmul(bmul(bmul(bmul(bmul(XY, bpow(a0t, 2)), bpow(b0t, 2)), D12_3), D13_3), bmul(D23_3, D23_3)), 4 * U2 * U3)
    Phit = badd(bmul(Tt, Tt), sP, -1)
    fco = {}
    for (i, j), v in Phit.items():
        fco.setdefault(j, {})
        fco[j][i] = fco[j].get(i, acb(0)) + v

    def poly_of(dct):
        if not dct:
            return acb_poly([0])
        n = max(dct) + 1
        return acb_poly([dct.get(i, acb(0)) for i in range(n)])
    F = {j: poly_of(fco.get(j, {})) for j in range(27)}
    L = m3 * U2
    Yn = acb_poly([-U3 * m1 * U2, 0, 0, -U3 * m2])

    def red(off):
        out = acb_poly([0])
        for q in range(9):
            out += F[3 * q + off] * L ** (8 - q) * Yn ** q
        return out
    A, B, C = (red(0), red(1), red(2))
    N = L ** 2 * A ** 3 + L * Yn * B ** 3 + Yn ** 2 * C ** 3 - 3 * L * Yn * A * B * C
    return (A, B, C, Yn, L, N, max((j for j in fco)))

def mpq(s):
    f = Fraction(s)
    return mp.mpf(f.numerator) / f.denominator

def base_point(br, eps, a, tau):
    m1 = eps
    m2 = (1 - eps) / (2 + eps * a)
    m3 = 1 - eps - m2
    t = 1 + eps * tau
    T = t ** 3
    I = mp.mpc(0, 1)
    zz = (T - I) / (T + I)
    zz2, zz3 = (mp.mpc(1), zz) if br == 'PM' else (zz, mp.mpc(1))
    return dict(m1=m1, m2=m2, m3=m3, t=t, T=T, zz=zz, zz2=zz2, zz3=zz3)

def uroots(b):
    m1, m2, m3, zz2, zz3 = (b['m1'], b['m2'], b['m3'], b['zz2'], b['zz3'])
    D = m2 ** 3 * zz2 ** 2 + m3 ** 3 * zz3 ** 2
    co = [m1 * m2 ** 2 * zz2 ** 2, 2 * m1 ** 2 * m2 * zz2, m1 ** 3 + D, 2 * m1 * m2 ** 2 * zz2, m1 ** 2 * m2]
    rs = mp.polyroots(co, maxsteps=4000, extraprec=4 * PREC)
    out = []
    for u2 in rs:
        u3 = -(m1 + m2 * zz2 * u2) / (m3 * zz3)
        rA = abs(m1 + m2 * zz2 * u2 + m3 * zz3 * u3)
        rB = abs(m1 * u2 ** 2 * u3 ** 2 + m2 * u3 ** 2 + m3 * u2 ** 2) / (abs(m1 * u2 ** 2 * u3 ** 2) + abs(m2 * u3 ** 2) + abs(m3 * u2 ** 2))
        out.append(dict(u2=u2, u3=u3, resA=rA, resB=rB))
    out.sort(key=lambda r: abs(r['u2']))
    return (D, out)

def name_roots(br, b, rts):
    O = rts[1:]
    w = mp.conj(b['zz']) if br == 'PM' else b['zz']
    for r in O:
        r['h11'] = mp.im(r['u2'] * w)
    iN2 = min(range(3), key=lambda k: abs(O[k]['u2']))
    oth = [k for k in range(3) if k != iN2]
    O[iN2]['name'] = 'N2'
    sgn = [O[k]['h11'] for k in oth]
    if sgn[0] > 0 and sgn[1] < 0:
        O[oth[0]]['name'], O[oth[1]]['name'] = ('F+', 'F-')
        decided = True
    elif sgn[0] < 0 and sgn[1] > 0:
        O[oth[0]]['name'], O[oth[1]]['name'] = ('F-', 'F+')
        decided = True
    else:
        O[oth[0]]['name'], O[oth[1]]['name'] = ('F?a', 'F?b')
        decided = False
    rts[0]['name'] = 'N1'
    mods = sorted((abs(r['u2']) for r in O))
    return (decided, (mods[1] - mods[0]) / mods[1])

def classes_at(b, u2m, u3m):
    m1m, m2m, m3m = (b['m1'], b['m2'], b['m3'])
    u2, u3 = (to_acb(u2m), to_acb(u3m))
    A, B, C, Yn, L, N, ydeg = eliminant(to_acb(m1m), to_acb(m2m), to_acb(m3m), u2, u3)
    try:
        roots0 = N.roots(maxprec=PREC * 4)
    except Exception as ex:
        return (None, dict(err='roots failed: %s' % ex, degN=N.degree()))
    dN = N.derivative()
    roots = []
    npol = 0
    for r in roots0:
        xm = r.mid()
        prev = None
        for _ in range(14):
            st = N(xm) / dN(xm)
            xm = (xm - st).mid()
            a_st = abs(st).mid()
            if a_st <= abs(xm).mid() * arb(2) ** (-(PREC - 64)) or (prev is not None and (not a_st < prev)):
                break
            prev = a_st
        npol = max(npol, _ + 1)
        roots.append(xm)
    out = []
    bad = []
    for r in roots:
        x = acb_to_mp(r)
        Ax, Bx, Cx = (acb_to_mp(A(r)), acb_to_mp(B(r)), acb_to_mp(C(r)))
        Ynx = acb_to_mp(Yn(r))
        Lm = m3m * u2m ** 2
        yc = [mp.root(Ynx / Lm, 3) * mp.exp(2j * mp.pi * k / 3) for k in range(3)]
        ry = sorted((abs(Ax + Bx * v + Cx * v ** 2) / (abs(Ax) + abs(Bx * v) + abs(Cx * v ** 2)) for v in yc))
        y = min(yc, key=lambda v: abs(Ax + Bx * v + Cx * v ** 2) / (abs(Ax) + abs(Bx * v) + abs(Cx * v ** 2)))
        den12 = (u2m ** 2 - 1) * (x ** 2 - u2m ** 2)
        den13 = (u3m ** 2 - 1) * (y ** 2 - u3m ** 2)
        den23 = (u3m ** 2 - u2m ** 2) * (u2m ** 2 * y ** 2 - u3m ** 2 * x ** 2)
        if abs(x) == 0 or abs(y) == 0 or abs(den12) == 0 or (abs(den13) == 0) or (abs(den23) == 0):
            bad.append(dict(x=x, why='zero denominator'))
            continue
        q12 = u2m ** 2 * x ** 2 / den12
        q13 = u3m ** 2 * y ** 2 / den13
        q23 = u2m ** 2 * u3m ** 2 * x ** 2 * y ** 2 / den23
        a0 = u3m ** 2 * y ** 2 * (m1m * u2m ** 2 + m2m) * (u2m ** 4 - x ** 2)
        b0 = m3m * u2m ** 2 * x ** 2 * (u3m ** 4 - y ** 2)
        g0 = m3m * u2m ** 2 * (u2m ** 4 * y ** 2 - u3m ** 4 * x ** 2)
        c12 = mp.sqrt(q12)
        cand = []
        for s13, s23 in itertools.product((1, -1), (1, -1)):
            c13, c23 = (s13 * mp.sqrt(q13), s23 * mp.sqrt(q23))
            Mv = c12 ** 3 * a0 + c13 ** 3 * b0 + c23 ** 3 * g0
            sc = abs(c12 ** 3 * a0) + abs(c13 ** 3 * b0) + abs(c23 ** 3 * g0)
            cand.append((abs(Mv) / sc if sc != 0 else mp.inf, [x, y, c12, c13, c23]))
        cand.sort(key=lambda c: c[0])
        best, second = (cand[0], cand[1])
        ok = best[0] < mp.mpf(10) ** (-30)
        why = '' if ok else 'M row residual %s' % mp.nstr(best[0], 3)
        for nm, (p, q) in (('x2=u2^2', (x ** 2, u2m ** 2)), ('y2=u3^2', (y ** 2, u3m ** 2)), ('u2y=u3x', (u2m ** 2 * y ** 2, u3m ** 2 * x ** 2))):
            if abs(p - q) < mp.mpf(10) ** (-30) * max(abs(p), abs(q)):
                ok = False
                why = nm
        if ok:
            out.append(dict(z=best[1], mres=best[0], mres2=second[0], yres=ry[0], yres2=ry[1]))
        else:
            bad.append(dict(x=x, why=why))
    return (out, dict(degN=N.degree(), nroots=len(roots), nbad=len(bad), npol=npol, bad=[(mp.nstr(abs(d['x']), 5), d['why']) for d in bad]))

def killq(b, u2, u3, z):
    m1, m2, m3, t = (b['m1'], b['m2'], b['m3'], b['t'])
    x, y, c12, c13, c23 = z
    A1 = u3 ** 2 * (1 - x ** 3)
    B1 = (c12 ** 3 * m1 * u2 ** 2 * u3 ** 2 * (u2 ** 2 - 1) + c12 ** 3 * m2 * u3 ** 2 * x ** 3 * (u2 ** 2 - 1) + c13 ** 3 * m3 * u2 ** 2 * x ** 3 * (u3 ** 2 - 1) + c23 ** 3 * m3 * u2 ** 2 * (u2 ** 2 - u3 ** 2)) / u2 ** 2
    Mc = m2 * c12 ** 3 * (u2 ** 2 - 1) / u2 ** 2 + m3 * c13 ** 3 * (u3 ** 2 - 1) / u3 ** 2
    M5 = -B1 / A1 - Mc
    L0 = Mc - m2 * c12 ** 3 * (1 - u2 ** 2 / x ** 2) - m3 * c13 ** 3 * (1 - u3 ** 2 / y ** 2)
    num = m1 + m2 * u2 ** 2 * x + m3 * u3 ** 2 * y
    Ef = m1 * m2 * c12 + m1 * m3 * c13 + m1 * M5 + m2 * m3 * c23 + m2 * M5 * x + m3 * M5 * y
    Q = -A1 / B1 * Ef ** 3
    kap = 1 + (t + 1 / t) ** 3
    sig3 = m1 * m2 + m1 * m3 + m2 * m3
    aM, aL, aN, aQ = (abs(M5), abs(L0), abs(num), abs(Q))
    k = {}
    k['T2'] = abs(mp.im(M5)) / aM if aM else mp.mpf(0)
    k['T3re'] = abs(mp.im(num * mp.conj(L0))) / (aN * aL) if aN * aL else mp.mpf(0)
    k['T3m'] = 1 - aN / (9 * aL) if aL else mp.mpf(-1)
    if aQ:
        k['E'] = max(abs(mp.im(Q)) / aQ, max(mp.mpf(0), -mp.re(Q) / aQ))
    else:
        k['E'] = mp.mpf(0)
    sv = M5 * num * mp.conj(L0)
    k['S'] = -mp.re(sv) / abs(sv) if abs(sv) else mp.mpf(-1)
    k['K'] = min(abs(num - kap * L0), abs(num + kap * L0)) / (aN + kap * aL) if aN + kap * aL else mp.mpf(0)
    for nm, slo in (('H2', mp.mpf(2)), ('Ht', t + 1 / t)):
        MtH = aM * slo ** 3 + 1 + aM
        PH = aM ** 2 * slo ** 4 + aM * (1 + aM) * slo ** 3 + aM + sig3
        k[nm] = 1 - MtH * aQ / PH ** 3
    kap_eff = num / L0 if aL else mp.inf
    r3 = y ** 3 / x ** 3 - 1
    vals = dict(A1=A1, B1=B1, M5=M5, L0=L0, num=num, Q=Q, kap_eff=kap_eff, r3=r3)
    return (k, vals)

def negz(z):
    return [z[0], z[1], -z[2], -z[3], -z[4]]

def reldist(z1, z2):
    return max((abs(z1[k] - z2[k]) / max(abs(z1[k]), abs(z2[k])) for k in range(5)))

def add_sep(cl):
    for i, c in enumerate(cl):
        best = mp.inf
        for j, d in enumerate(cl):
            if i == j:
                continue
            best = min(best, reldist(c['z'], d['z']), reldist(c['z'], negz(d['z'])))
        c['sep'] = best
KILLS = ('T2', 'T3re', 'T3m', 'E', 'H2', 'Ht', 'S', 'K')

def best_kill(k):
    nm = max(KILLS, key=lambda n: k[n])
    return (nm, k[nm])

def census(br, eps, a, tau, want_classes=True):
    b = base_point(br, eps, a, tau)
    D, rts = uroots(b)
    decided, gap = name_roots(br, b, rts)
    res = dict(base=b, D=D, Dm=D / b['m1'], npc=bool(abs(D) < b['m1']), roots=rts, decided=decided, modgap=gap)
    if not want_classes:
        return res
    for r in rts if os.environ.get('NPCC_N1') == '1' else rts[1:]:
        cl, info = classes_at(b, r['u2'], r['u3'])
        r['info'] = info
        r['classes'] = cl
        if cl is None:
            continue
        with mp.workdps(60):
            for c in cl:
                k, v = killq(b, r['u2'], r['u3'], c['z'])
                c['kill'] = k
                c['vals'] = v
        with mp.workdps(30):
            add_sep(cl)
    return res

def logdist(z1, z2):
    s = mp.mpf(0)
    for k in range(5):
        if z1[k] == 0 or z2[k] == 0:
            s += 50
        else:
            s += abs(mp.log(abs(z1[k]) / abs(z2[k]))) + abs(mp.arg(z1[k] / z2[k]))
    return s

def mpc_s(z, n=25):
    z = mp.mpc(z)
    return [mp.nstr(mp.re(z), n), mp.nstr(mp.im(z), n)]

def main():
    eps, a, tau = (mpq(EPS_S), mpq(A_S), mpq(TAU_S))
    eps2 = eps * mp.mpf(FAC.numerator) / FAC.denominator
    R1 = census(BR, eps, a, tau)
    R2 = census(BR, eps2, a, tau)
    b = R1['base']
    print('POINT %s eps %s a %s tau %s | m1 %s m2 %s m3 %s t %s | D/m1 %s abs %s NPC %s | names decided %s modgap %s' % (BR, EPS_S, A_S, TAU_S, mp.nstr(b['m1'], 6), mp.nstr(b['m2'], 8), mp.nstr(b['m3'], 8), mp.nstr(b['t'], 8), mp.nstr(R1['Dm'], 6), mp.nstr(abs(R1['Dm']), 6), R1['npc'], R1['decided'], mp.nstr(R1['modgap'], 4)))
    for r in R1['roots']:
        print('  root %-3s u2 %s (abs %s) u3 %s  h11 %s  resA %s resB %s' % (r['name'], mp.nstr(r['u2'], 10), mp.nstr(abs(r['u2']), 6), mp.nstr(r['u3'], 10), mp.nstr(r.get('h11', mp.mpf(0)), 5), mp.nstr(r['resA'], 2), mp.nstr(r['resB'], 2)))
    rec = dict(br=BR, eps=EPS_S, a=A_S, tau=TAU_S, prec=PREC, m=[mp.nstr(b[k], 30) for k in ('m1', 'm2', 'm3')], t=mp.nstr(b['t'], 30), Dm=mpc_s(R1['Dm']), npc=R1['npc'], decided=R1['decided'], modgap=mp.nstr(R1['modgap'], 6), roots=[], eps2=mp.nstr(eps2, 30))
    for r in R1['roots']:
        rr = dict(name=r['name'], u2=mpc_s(r['u2']), u3=mpc_s(r['u3']), h11=mp.nstr(r.get('h11', mp.mpf(0)), 10))
        if r['name'] == 'N1' and os.environ.get('NPCC_N1') != '1':
            rec['roots'].append(rr)
            continue
        rr['info'] = r['info']
        cl = r['classes']
        if cl is None:
            print('  ROOT %s: ROOTS FAILED %s' % (r['name'], r['info']))
            rec['roots'].append(rr)
            continue
        r2 = min(R2['roots'] if os.environ.get('NPCC_N1') == '1' else R2['roots'][1:], key=lambda q: abs(q['u2'] - r['u2']))
        cl2 = r2.get('classes') or []
        used = set()
        rows = []
        lowp = mp.workdps(30)
        lowp.__enter__()
        for c in cl:
            ex = None
            if cl2:
                cands = sorted(((logdist(c['z'], cl2[k]['z']), k) for k in range(len(cl2)) if k not in used))
                j = cands[0][1] if cands else None
                c['mq'] = cands[0][0] / cands[1][0] if len(cands) > 1 and cands[1][0] != 0 else mp.mpf(0)
                if j is not None:
                    used.add(j)
                    c2 = cl2[j]
                    lf = mp.log(mp.mpf(FAC.numerator) / FAC.denominator)
                    q1 = [abs(v) for v in c['z']] + [abs(c['vals'][n]) for n in ('M5', 'L0', 'num', 'Q', 'r3')] + [c['sep']]
                    q2 = [abs(v) for v in c2['z']] + [abs(c2['vals'][n]) for n in ('M5', 'L0', 'num', 'Q', 'r3')] + [c2['sep']]
                    ex = [float(mp.log(q2[i] / q1[i]) / lf) if q1[i] != 0 and q2[i] != 0 and (q1[i] != mp.inf) and (q2[i] != mp.inf) else float('nan') for i in range(11)]
            nm, mg = best_kill(c['kill'])
            rows.append(dict(z=[mpc_s(v) for v in c['z']], kill={n: mp.nstr(c['kill'][n], 8) for n in KILLS}, best=nm, best_margin=mp.nstr(mg, 8), exps=ex, sep=mp.nstr(c['sep'], 6), r3=mpc_s(c['vals']['r3'], 12), M5=mpc_s(c['vals']['M5'], 12), L0=mpc_s(c['vals']['L0'], 12), num=mpc_s(c['vals']['num'], 12), Q=mpc_s(c['vals']['Q'], 12), kap_eff=mpc_s(c['vals']['kap_eff'], 12), mres=mp.nstr(c['mres'], 3), mres2=mp.nstr(c['mres2'], 3), yres=mp.nstr(c['yres'], 3), yres2=mp.nstr(c['yres2'], 3), mq=mp.nstr(c.get('mq', mp.mpf(-1)), 3)))
        lowp.__exit__(None, None, None)
        rr['classes'] = rows
        rec['roots'].append(rr)
        nk = {n: sum((1 for c in cl if c['kill'][n] > mp.mpf(10) ** (-12))) for n in KILLS}
        unk = [c for c in cl if max((c['kill'][n] for n in KILLS)) <= mp.mpf(10) ** (-12)]
        mins = min((max((c['kill'][n] for n in KILLS)) for c in cl)) if cl else None
        msep = min((c['sep'] for c in cl)) if cl else None
        mmq = max((c.get('mq', mp.mpf(0)) for c in cl)) if cl else None
        print('  ROOT %s: degN %d roots %d genuine %d bad %d npol %d | killed by T2 %d T3re %d T3m %d E %d H2 %d Ht %d S %d K %d | UNKILLED %d | min best margin %s | min sep %s | worst match ratio %s' % (r['name'], r['info']['degN'], r['info']['nroots'], len(cl), r['info']['nbad'], r['info'].get('npol', -1), nk['T2'], nk['T3re'], nk['T3m'], nk['E'], nk['H2'], nk['Ht'], nk['S'], nk['K'], len(unk), mp.nstr(mins, 4) if mins is not None else '-', mp.nstr(msep, 4) if msep is not None else '-', mp.nstr(mmq, 3) if mmq is not None else '-'))
        fam = {}
        for row in rows:
            sig = tuple((round(e * 2) / 2 if e == e else 99.0 for e in row['exps'][:5])) if row['exps'] else None
            fam.setdefault(sig, []).append(row)
        for sig, lst in sorted(fam.items(), key=lambda kv: (kv[0] is None, kv[0] or ())):
            bests = {}
            for row in lst:
                bests[row['best']] = bests.get(row['best'], 0) + 1
            worst = min(lst, key=lambda rw: mp.mpf(rw['best_margin']))
            ex = worst['exps']
            print('     family exps(x y c12 c13 c23) %s : %d classes | best kills %s | worst best margin %s (%s) | exps(M5 L0 num Q r3 sep) %s' % (sig, len(lst), bests, worst['best_margin'], worst['best'], None if not ex else [round(e, 2) for e in ex[5:]]))
    json.dump(rec, open(OUT, 'w'), indent=1)
    print('DUMP %s' % OUT)
    sys.stdout.flush()
if __name__ == '__main__':
    main()
