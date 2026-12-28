"""The search: for every tube of one tube file two cofactors with integer coefficients that keep the mass ratio off the positive half-line, tested exactly, and the two Lean texts."""
import json
import math
import os
import re
import sys
import time
sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ.setdefault(v, '1')
sys.path.insert(0, sys.argv[1])
import numpy as np
import pk2_exact_v1 as X
import pk2_xg_twin_v2 as XT
import pk2_mixtm5_twin_v1 as MT
import pk2_gen_v7 as G
import tube_forms_v2 as TF
import gen_tube_scaled_v1 as GS
import tube_map_v1 as TM
import gen_tube_map_v1 as GM
HOM = {'1223': (1, 2, 23), '1213': (1, 2, 13), '1323': (1, 3, 23), '1113': (1, 1, 13), '1313': (1, 3, 13), '1123': (1, 1, 23), '1312': (1, 3, 12), '1212': (1, 2, 12), '1112': (1, 1, 12)}
HV2 = ('1113', '1313', '1123', '1312', '1212', '1112')
CHP = r'ChartSP1R0(Pl|H1223|H1213|H1323|H1113|H1313|H1123|H1312|H1212|H1112)(Mix1|Mx2|Mix3)V1'
CN = {'Mix1': (0, 'mix1'), 'Mx2': (1, 'mix2'), 'Mix3': (2, 'mix3')}
S = 64
GR = np.array([(a, b, d) for a in np.linspace(-1, 1, 5) for b in np.linspace(-1, 1, 5) for d in np.linspace(-1, 1, 5)])

def monos(d):
    return [(i, j, n - i - j) for n in range(d + 1) for i in range(n + 1) for j in range(n + 1 - i)]

VM = {d: np.array([[np.prod([z[i] ** m[i] for i in range(3)]) for m in monos(d)] for z in GR]) for d in (1, 2, 3, 4)}

_CH = np.cos(np.pi * (np.arange(7) + .5) / 7)
G7 = np.array([(a, b, d) for a in _CH for b in _CH for d in _CH])
M6 = monos(6)
V7 = np.array([[np.prod([z[i] ** m[i] for i in range(3)]) for m in M6] for z in G7])
P7 = np.load(os.environ['P7FILE']) if os.environ.get('P7FILE') else np.linalg.pinv(V7)
D6 = np.array([sum(m) for m in M6])

def big_product(a, b):
    c = [int(x) for x in os.environ.get('BLOCKS', '').split(',') if x]
    if not c:
        return a @ b
    c, s = [0] + c + [a.shape[1]], None
    for i, j in zip(c, c[1:]):
        t = a[:, i:j] @ b[i:j]
        s = t if s is None else s + t
    return s

def coef_fit(N, D, ch, dR, it=25):

    V = V7[:, [M6.index(m) for m in monos(dR)]]
    Nh = N * (V7[:, [M6.index(m) for m in monos(CHD)]] @ ch) ** 2
    rows, rhs, part = [], [], []
    for k, (F, sg) in enumerate(((D, -1), (Nh, 1))):
        A = big_product(P7, V * F[:, None])
        rows += [np.hstack([A.real, -A.imag]) * sg, np.hstack([A.imag, A.real])[D6 > 4] * sg]
        rhs += [(D6 == 0).astype(float), np.zeros((D6 > 4).sum())]
        part += [np.full(len(D6), k), np.full((D6 > 4).sum(), k)]
    A, b, part = np.vstack(rows), np.concatenate(rhs), np.concatenate(part)
    w = np.ones(len(b))
    best = (9e9, None)
    pw = np.ones(2)
    for _ in range(it):
        x = np.linalg.lstsq(A * w[:, None], b * w, rcond=1e-12)[0]
        r = np.abs(A @ x - b)
        l = np.array([r[part == 0].sum(), r[part == 1].sum()])
        if l.max() < best[0]:
            best = (l.max(), x)
        pw = pw * (l / l.max()) ** .5
        w = np.sqrt(pw[part] / np.maximum(r, 1e-4 * l.max()))
    x = best[1]
    return best[0], x[:V.shape[1]] + 1j * x[V.shape[1]:]

CHD = 2
_PAT = {}

def pattern(chart):

    if chart not in _PAT:
        _PAT[chart] = None
        for d in os.environ.get('CHARTSRC', '').split(':'):
            f = os.path.join(d, 'PK2', chart + '.lean')
            if d and os.path.exists(f):
                m = re.search(r'-- EKSL-PATTERN cls=(\w+) EX=([-0-9,]+) E2=([-0-9,]+) MU=(\d+) MC=(\d+) MT=(\d+)', open(f).read())
                if m:
                    K = {'mix1': 0, 'mx2': 1, 'mix2': 1, 'mix3': 2}[m.group(1)]
                    iv = lambda v: [int(x) for x in v.split(',')]
                    _PAT[chart] = (K, ('mix1', 'mix2', 'mix3')[K], (iv(m.group(2)), int(m.group(4)), int(m.group(5)), int(m.group(6)), iv(m.group(3))))
                    break
    return _PAT[chart]

def parse(path):

    T = open(path).read()
    ev = lambda s: eval(s, {'__builtins__': {}})
    out = []
    for m in re.finditer(r'^namespace (\w+)\.(\S+)\n(.*?)^end \1\.\2$', T, re.M | re.S):
        b = m.group(3)
        if '\ndef wd ' not in b:
            continue
        head = T[max(0, m.start() - 600):m.start()]

        def lst(nm):
            r = re.search(r'^noncomputable def %s : [^\n]*?:= (.*?)(?=\n\n|\n(?:noncomputable )?def |\ntheorem )' % nm, b, re.M | re.S)
            txt = r.group(1)
            assert re.fullmatch(r'[\d\s\[\](),\-]*', txt), 'unexpected text in ' + nm
            return ev(txt)
        ch = re.search(r'on chart PK2\.(\w+)', head)
        k = re.search(r'genvR2 K(\d+) ', b)
        out.append(dict(name=m.group(2), ns=m.group(1), wd=int(re.search(r'^def wd : \S+ := (\d+)', b, re.M).group(1)), ts6=lst('ts6'), radN=lst('radN'), pcs=lst('pcs'), cenSt=lst('cenSt'),
                        par=lst('parSt'), LR=int(k.group(1)), chart=ch.group(1) if ch else '?'))
    return out

def fields(w, wd, n):

    o = []
    for _ in range(n):
        f = w % (1 << wd)
        o.append(-(f >> 1) if f & 1 else f >> 1)
        w >>= wd
    return o

def recut(t, m):

    pc = []
    for a, (M, e) in enumerate(m):
        c, h = t['pcs'][a][0][1], t['pcs'][a][1][1]
        if h % (1 << e) or (M * h) % (1 << e):
            return None
        pc.append([(t['pcs'][a][0][0], c + M * h // (1 << e)), (t['pcs'][a][1][0], h >> e)])
    ts = [tuple(x) for x in t['ts6']]
    D = max(max(x) for x in ts)
    k = sum(e for _, e in m) * D
    nu = len(t['cenSt'])
    new, rad, dls, ts0, accs = [], list(t['radN']), [[] for _ in range(2 * nu)], ts, {}
    for j, st in enumerate(t['cenSt']):
        assert len(st) == 1
        for part in (0, 1):
            acc = {}
            for mo, d in zip(ts0, fields(st[0][part], t['wd'], len(ts0))):
                if d:
                    tm = {mo: d}
                    for a, (M, e) in enumerate(m):
                        if e:
                            z = {}
                            for mm, v in tm.items():
                                n = mm[a]
                                for b in range(n + 1):
                                    x = list(mm)
                                    x[a] = b
                                    x = tuple(x)
                                    z[x] = z.get(x, 0) + v * (1 << (e * (D - n))) * math.comb(n, b) * M ** (n - b)
                            tm = z
                    for mm, v in tm.items():
                        acc[mm] = acc.get(mm, 0) + v
            accs[j, part] = acc
    ts = ts0 + sorted({mm for acc in accs.values() for mm, v in acc.items() if v} - set(ts0))
    for j in range(nu):
        ws = []
        for part in (0, 1):
            acc, i = accs[j, part], j + nu * part
            f = [(2 * acc.get(mm, 0) + (1 << k)) >> (k + 1) for mm in ts]
            dls[i] = [acc.get(mm, 0) - v * (1 << k) for mm, v in zip(ts, f)]
            rad[i] = t['radN'][i] + -(-sum(map(abs, dls[i])) // (1 << k))
            ws.append(f)
        new.append(ws)
    wd = max(abs(v) for ws in new for f in ws for v in f).bit_length() + 2
    enc = lambda f: sum((2 * abs(v) + (v < 0)) << (wd * i) for i, v in enumerate(f))
    return dict(t, wd=wd, radN=rad, pcs=pc, cenSt=[[(enc(a), enc(b))] for a, b in new], D=D, ts6=ts, dls=dls)

def cut_side(t, side, maxleaf, maxdep, first):

    cnt = [1]

    def go(m, dep):
        t2 = recut(t, m) if any(e for _, e in m) else t
        if t2 is None:
            return ('O', m, 'NO_CUT')
        r = tube(t2, (side,))[side] if dep else (False, first, 0, (0, 0), None, None, 0)
        if r[0]:
            return ('L', m, t2, r)
        if dep >= maxdep or cnt[0] >= maxleaf or r[1] == 'CHART_NOT_COVERED':
            return ('O', m, r[1])
        var = VARI.get(t2['name'], [1, 1, 1])
        a = int(np.argmax(var))
        cnt[0] += 1
        M, e = m[a]
        kids = [go(m[:a] + ((2 * M + s_, e + 1),) + m[a + 1:], dep + 1) for s_ in (-1, 1)]
        return ('N', m, kids[0], kids[1])
    return go(((0, 0),) * 3, 0)

def closed(n):
    return n[0] == 'L' or (n[0] == 'N' and closed(n[2]) and closed(n[3]))

def leaves(n):
    return [n] if n[0] != 'N' else leaves(n[2]) + leaves(n[3])

VARI = {}

def tube(t, sides=(0, 1)):

    m = re.fullmatch(CHP, t['chart'])
    pc = t['pcs']
    mp = None if m else TM.spec(t['chart'])
    sp = None if m or mp else pattern(t['chart'])
    if not (m or sp or mp) or any(t['par']) or [[e[0] for e in p] for p in pc] != [[(0, 0, 0), (1, 0, 0)], [(0, 0, 0), (0, 1, 0)], [(0, 0, 0), (0, 0, 1)]] or t['LR'] not in (6, 8, 10, 12):
        return [(False, 'CHART_NOT_COVERED', 0, (0, 0), None, None, 0)] * 2
    K = CN[m.group(2)][0] if m else mp.K if mp else sp[0]
    hom = HOM[m.group(1)[1:]] if m and m.group(1) != 'Pl' else None
    FO = (lambda y_, p_, f_: TF.forms_scaled(y_, p_, K, f_, *sp[2])) if sp else (lambda y_, p_, f_: tuple(z.v for z in TM.forms_map(y_, p_, mp, f_)[:2])) if mp else (lambda y_, p_, f_: TF.forms(y_, p_, K, f_)) if hom is None else (lambda y_, p_, f_: TF.forms_hom(y_, p_, K, f_, *hom))
    KR = MT.mk_kit(t['LR'], S, 192)
    IR = XT.MixI(KR)
    OR = XT.XOpsG(IR, 10)
    cen = [XT.gdataX(KR, t['wd'], t['ts6'], st) for st in t['cenSt']]
    nu = len(cen)
    if nu != (getattr(mp, 'n', 6) if mp else 6) or len(t['radN']) != 2 * nu:
        return [(False, 'CHART_NOT_COVERED', 0, (0, 0), None, None, 0)] * 2
    env = [XT.gwiden(cen[j], t['radN'][j] + t['radN'][nu + j]) for j in range(nu)]
    box = [(p[0][1] / 2 ** S, p[1][1] / 2 ** S) for p in pc]
    y = []
    for c in cen:
        v = np.zeros(len(GR), complex)
        for q, w in ((0, 1), (1, 1j)):
            for mo, d in MT.digits(KR, c.cs[0][q]).items():
                if d:
                    v = v + w * (d / 2 ** S) * GR[:, 0] ** mo[0] * GR[:, 1] ** mo[1] * GR[:, 2] ** mo[2]
        y.append(v)
    p = [box[i][0] + box[i][1] * GR[:, i] for i in range(3)]
    ND = [FO(y, p, f) for f in range(4)]
    rat = ND[0][0] / ND[0][1]

    pick = [q for q in range(len(GR)) if all(v in (-1, 0, 1) for v in GR[q])]
    yk, pk = [v[pick] for v in y], [v[pick] for v in p]
    noise = np.zeros((4, 2, len(pick)))
    for j in range(nu):
        rj = (t['radN'][j] + t['radN'][nu + j]) / 2 ** S
        ee = 1e-6 * np.abs(yk[j])
        z = list(yk)
        z[j] = yk[j] + ee
        for f in range(4):
            a, b = FO(z, pk, f)
            for w, (v1, v0) in enumerate(((a, ND[f][0][pick]), (b, ND[f][1][pick]))):
                noise[f, w] += np.abs(v1 - v0) / ee * rj / np.abs(v0)
    noise = np.nan_to_num(noise, nan=1e9, posinf=1e9).max(axis=2).sum(axis=1)
    order = [int(f) for f in np.argsort(noise * np.array([.7, 1, 1, 1]))[:2]]
    gi = np.arange(125).reshape(5, 5, 5)
    va = []
    for a in range(3):
        lo, hi = np.take(gi, 0, a).ravel(), np.take(gi, 4, a).ravel()
        with np.errstate(all='ignore'):
            va.append(float(np.nan_to_num(sum(np.abs(np.log(z[lo] / z[hi])).max() for z in ND[order[0]]), nan=50., posinf=50.)))
    VARI[t['name']] = va
    res = []
    z0 = [[((0, 0, 0), 0)]] * 5
    n = len(GR)
    rat = ND[order[0]][0] / ND[order[0]][1]
    for side in (0, 1):
        if side not in sides:
            res.append((False, 'SKIP', 0, (0, 0), None, None, 0))
            continue
        ra = -rat if side else rat
        f = f0 = np.angle(ra * np.exp(-1j * np.angle(ra[62]))) + np.angle(ra[62])
        ph = (math.degrees(f.min()), math.degrees(f.max()))
        if not np.all(np.isfinite(ra)) or f.min() * f.max() <= 0 or np.abs(f).max() >= 1.999 * math.pi:
            res.append((False, 'RATIO_CAN_BE_POSITIVE', 0, ph, None, None, 0))
            continue
        best = (9e9, None, None, 0)
        for fo, dR, lam in [(f, a, b) for f in order for a, b in ((2, .5), (2, .25), (3, .25), (2, .12), (3, .12))]:
            N, D = ND[fo]
            ra = N / D * (-1 if side else 1)
            f = np.angle(ra * np.exp(-1j * f0[62])) + f0[62]
            if not np.all(np.isfinite(ra)) or f.min() * f.max() <= 0 or np.abs(f).max() >= 1.999 * math.pi:
                continue
            Q, outs = GS.prog_scaled(K, fo, sp[2])[:2] if sp else TM.prog_map(G, t['chart'], fo)[:2] if mp else TF.prog(G, K, fo, hom)
            V, V4 = VM[dR], VM[4]
            am = np.abs(N / D) * np.sin(f * (1 - lam)) / np.sin(f * lam)
            if np.any(am <= 0):
                continue
            ch = np.linalg.lstsq(V * np.sqrt(am)[:, None], np.ones(n), rcond=None)[0]
            Nh = N * (V @ ch) ** 2 * (-1 if side else 1)
            M1, M2 = V * D[:, None], V * Nh[:, None]
            so = np.linalg.lstsq(np.vstack([np.hstack([M1.real, -M1.imag]), np.hstack([M2.real, -M2.imag])]), np.concatenate([-np.ones(n), np.ones(n)]), rcond=1e-10)[0]
            co = so[:V.shape[1]] + 1j * so[V.shape[1]:]
            gv = V @ co
            r1 = np.linalg.lstsq(V4, (gv * D).imag, rcond=None)[0]
            r2 = np.linalg.lstsq(V4, -(gv * Nh).imag, rcond=None)[0]
            st = [[(mo, int(round(float(v) * 2 ** S))) for v, mo in zip(cf, monos(d)) if round(float(v) * 2 ** S)] or [((0, 0, 0), 0)]
                  for cf, d in ((co.real, dR), (co.imag, dR), (ch, dR), (r1, 4), (r2, 4))]
            par = pc + (st + z0 if side == 0 else z0 + st)
            regs = X.tvalues(OR, [XT.gparX(KR, c) for c in par] + env, Q)
            cs, w = [], 0
            for o in outs[2 * side:2 * side + 2]:
                r = X.tget(OR, regs, o)
                a, b = (MT.c0(KR, r.cs[0][0]), MT.c0(KR, r.cs[0][1])) if r.cs else (0, 0)
                rx = int(XT.gmagN(IR, XT.gsub(IR, r, XT.gcstD(IR, a, b, S))))
                cs.append((int(a), int(b), S, rx))
                w = max(w, rx / a if a > 0 else 999.0)
            if w < best[0]:
                best = (w, st, cs, fo)
            if w < 1:
                break
        if 1 <= best[0] < (60 if t.get('D') is None else 4):
            y7 = []
            for c in cen:
                v = np.zeros(len(G7), complex)
                for q, w in ((0, 1), (1, 1j)):
                    for mo, d in MT.digits(KR, c.cs[0][q]).items():
                        if d:
                            v = v + w * (d / 2 ** S) * G7[:, 0] ** mo[0] * G7[:, 1] ** mo[1] * G7[:, 2] ** mo[2]
                y7.append(v)
            p7 = [box[i][0] + box[i][1] * G7[:, i] for i in range(3)]
            cand = []
            for fo in order:
                N, D = FO(y7, p7, fo)
                N = -N if side else N
                f = np.angle(N / D * np.exp(-1j * f0[62])) + f0[62]
                if not np.all(np.isfinite(N / D)) or f.min() * f.max() <= 0 or np.abs(f).max() >= 1.999 * math.pi:
                    continue
                for dR in (2, 3, 4):
                    for lam in (.5, .35, .2):
                        am = np.abs(N / D) * np.sin(f * (1 - lam)) / np.sin(f * lam)
                        if np.any(am <= 0):
                            continue
                        VC = V7[:, [M6.index(m) for m in monos(CHD)]]
                        ch = np.linalg.lstsq(VC * np.sqrt(am)[:, None], np.ones(len(G7)), rcond=None)[0]
                        l1, co = coef_fit(N, D, ch, dR)
                        cand.append((l1, fo, dR, co, ch, N, D))
            for l1, fo, dR, co, ch, N, D in sorted(cand, key=lambda z: z[0])[:3]:
                if l1 > 1.1:
                    continue
                Q, outs = GS.prog_scaled(K, fo, sp[2])[:2] if sp else TM.prog_map(G, t['chart'], fo)[:2] if mp else TF.prog(G, K, fo, hom)
                gv = V7[:, [M6.index(m) for m in monos(dR)]] @ co
                Nh = N * (V7[:, [M6.index(m) for m in monos(CHD)]] @ ch) ** 2
                r1, r2 = (P7 @ (gv * D).imag)[D6 <= 4], (P7 @ -(gv * Nh).imag)[D6 <= 4]
                st = [[(mo, int(round(float(v) * 2 ** S))) for v, mo in zip(cf, monos(d)) if round(float(v) * 2 ** S)] or [((0, 0, 0), 0)]
                      for cf, d in ((co.real, dR), (co.imag, dR), (ch, CHD), (r1, 4), (r2, 4))]
                par = pc + (st + z0 if side == 0 else z0 + st)
                regs = X.tvalues(OR, [XT.gparX(KR, c) for c in par] + env, Q)
                cs, w = [], 0
                for o in outs[2 * side:2 * side + 2]:
                    r = X.tget(OR, regs, o)
                    a, b = (MT.c0(KR, r.cs[0][0]), MT.c0(KR, r.cs[0][1])) if r.cs else (0, 0)
                    rx = int(XT.gmagN(IR, XT.gsub(IR, r, XT.gcstD(IR, a, b, S))))
                    cs.append((int(a), int(b), S, rx))
                    w = max(w, rx / a if a > 0 else 999.0)
                if os.environ.get('SHOWL1'):
                    print('   L1', t['name'], side, fo, dR, round(l1, 3), '->', round(w, 3))
                if w < best[0]:
                    best = (w, st, cs, fo)
                if w < 1:
                    break
        res.append((best[0] < 1, 'ok' if best[0] < 1 else 'ENCLOSURE', best[0], ph, best[1], best[2], best[3]))
    return res

def main():
    src, mod, out = sys.argv[2:5]
    xn = sys.argv[5] if len(sys.argv) > 5 else re.sub(r'[^A-Za-z0-9_]', '_', mod.replace('PK2.', ''))
    il = lambda v: '(%d)' % v if v < 0 else '%d' % v
    zl = lambda v: '.ofNat (nat_lit %d)' % v if v >= 0 else '.negSucc (nat_lit %d)' % (-v - 1)
    nl = lambda v: 'nat_lit %d' % v
    op = 'set_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option linter.all false\n'
    TS = parse(src)
    anyH = any(re.fullmatch(CHP, t['chart']) and 'H1' in t['chart'] for t in TS)
    any2 = any(re.fullmatch(CHP, t['chart']) and re.fullmatch(CHP, t['chart']).group(1)[1:] in HV2 for t in TS)
    SC = sorted({t['chart'] for t in TS if not re.fullmatch(CHP, t['chart']) and (TM.spec(t['chart']) or pattern(t['chart']))})
    for c in SC:
        mp = TM.spec(c)
        p_ = pattern(c) if not mp else None
        if not os.path.exists('%s/SEHV/CSG/%s.lean' % (out, c)):
            sv, sys.argv = sys.argv, ['x', sys.argv[1], out, c] if mp else ['x', sys.argv[1], out, c, p_[1], ','.join(map(str, p_[2][0]))] + [str(v) for v in p_[2][1:4]] + [','.join(map(str, p_[2][4]))]
            (GM if mp else GS).main()
            sys.argv = sv
    if os.environ.get('TWINONLY'):
        only = set(open(os.environ['ONLY']).read().split()) if os.environ.get('ONLY') else None
        for t in TS:
            if only is not None and t['name'] not in only:
                continue
            t0 = time.process_time()
            for s, x in enumerate(tube(t)):
                print('\t'.join([t['name'], 'AB'[s], 'PASS' if x[0] else 'OPEN', x[1], str(x[6]), '%.3f' % min(x[2], 9999), '%.1f' % x[3][0], '%.1f' % x[3][1], '%.1f' % (time.process_time() - t0), t['chart']]), flush=True)
        return
    any7 = any(getattr(TM.spec(c), 'n', 6) != 6 for c in SC)
    A = ['import %s' % mod, 'import SEHV.TubeTestV2'] + ['import SEHV.TubeTestNV1'] * any7 + ['import SEHV.TubeProgHV1'] * (anyH or bool(SC)) + ['import SEHV.TubeProgHL2'] * any2 + ['import SEHV.CSP.%s' % c for c in SC] + ['', op, '/-! # SEHV.TT.%s: kernel tests of the mass kill for the tubes of %s (seHv1 py/tube_kill_cmd_v7.py) -/' % (xn, mod), '']
    B = ['import SEHV.TubeKill4V1'] + ['import SEHV.TubeKillHV1'] * anyH + ['import SEHV.TubeKillHV2'] * any2 + ['import SEHV.CSG.%s' % c for c in SC] + ['import SEHV.TT.%s' % xn, '', op, '/-! # SEHV.TK.%s: mass kill on the whole tubes of %s (seHv1 py/tube_kill_cmd_v7.py): every end, every mass -/' % (xn, mod), '']
    axA, axB, tab, npass, pcsr = [], [], [], 0, []
    CUT, CUTPOS = int(os.environ.get('CUT', '16')), int(os.environ.get('CUTPOS', '0'))
    for t in TS:
        t0 = time.process_time()
        r = list(tube(t))
        cutr = {}
        for s in (0, 1):
            if not r[s][0] and (r[s][1] == 'ENCLOSURE' and CUT and min(map(abs, r[s][3])) >= float(os.environ.get('CUTMIN', '1')) or r[s][1] == 'RATIO_CAN_BE_POSITIVE' and CUTPOS):
                n = cut_side(t, s, CUT if r[s][1] == 'ENCLOSURE' else CUTPOS, 10, r[s][1])
                if any(x[0] == 'L' for x in leaves(n)):
                    cutr[s] = n
                    if closed(n):
                        r[s] = (True, 'cut%d' % len(leaves(n)), max(x[3][2] for x in leaves(n)), r[s][3], None, None, -1)
                    pcsr += ['\t'.join([t['name'], 'AB'[s], 'PASS' if x[0] == 'L' else 'OPEN', x[3][1] if x[0] == 'L' else x[2], ';'.join('%d/%d' % (M, 1 << e) for M, e in x[1])]) for x in leaves(n)]
        dt = time.process_time() - t0
        for s in (0, 1):
            ok, why, w, ph, _, _, fo = r[s]
            npass += ok
            tab.append('\t'.join([t['name'], 'AB'[s], 'PASS' if ok else 'OPEN', why, str(fo), '%.3f' % min(w, 9999), '%.1f' % ph[0], '%.1f' % ph[1], '%.1f' % dt, t['chart']]))
        if not (r[0][0] or r[1][0] or cutr):
            continue
        rr, r = r, [x if x[6] != -1 else (False,) + tuple(x[1:]) for x in r]
        nm, kt = t['name'], 'K%d K%d_lok' % (t['LR'], t['LR'])
        mc, mp = re.fullmatch(CHP, t['chart']), TM.spec(t['chart'])
        sp = None if mp else pattern(t['chart'])
        K, cls = CN[mc.group(2)] if mc else (mp.K, mp.cls) if mp else sp[:2]
        hm = 'h' + mc.group(1)[1:] if mc and mc.group(1) != 'Pl' else ''
        z0 = [[((0, 0, 0), 0)]] * 5
        st = [x for s in (0, 1) for x in (r[s][4] if r[s][0] else z0)]
        cs = [(a, b, e, a - 1) for s in (0, 1) for a, b, e, _ in (r[s][5] if r[s][0] else [(1, 0, 0, 0)] * 2)]
        a6 = ' '.join('%s %s' % (il(p[0][1]), il(p[1][1])) for p in t['pcs'])
        tail = 'PK2.%s.wd PK2.%s.ts6 %s st PK2.%s.cenSt PK2.%s.radN' % (nm, nm, a6, nm, nm)
        A += ['namespace SEHV.TT.%s' % nm, 'open MixHoTM.V0 MixTM5 MixTMS MixTMKitsW192 PK2 SEHV.TubeTest2' + ' SEHV.TubeProgH' * bool(hm or not mc), '',
              'noncomputable def st : List (List ((ℕ × ℕ × ℕ) × ℤ)) := [%s]' % ',\n  '.join('[%s]' % ', '.join('((%s, %s, %s), %s)' % (nl(mo[0]), nl(mo[1]), nl(mo[2]), zl(v)) for mo, v in x) for x in st),
              'noncomputable def cs : List (ℤ × ℤ × ℕ × ℕ) := [%s]' % ', '.join('(%s, %s, %s, %s)' % (zl(a), zl(b), nl(e), nl(x)) for a, b, e, x in cs),
              'theorem side : sideOK %s st = true := by decide +kernel' % ' '.join(il(p[1][1]) for p in t['pcs'])]
        B += ['namespace SEHV.TK.%s' % nm, 'open MixHoTM.V0 MixTM5 MixTMS MixTMKitsW192 PK2 SEHV.TubeKill4' + ' SEHV.TubeKillH' * bool(hm) + ' SEHV.TubeKillG' * (not mc), '']
        ch = 'PK2.' + t['chart']
        ks = 'K%d PK2.%s.wd PK2.%s.ts6 PK2.%s.tsY %s PK2.%s.cenSt PK2.%s.radN %s.body %s.outB' % (t['LR'], nm, nm, nm, a6, nm, nm, ch, ch)
        us = '%s .%s %s rfl sub_K%d _ _ _ _ _ _ _ _ _ SEHV.TT.%s.st _ _ _ _ SEHV.TT.%s.cs SEHV.TT.%s.side'
        if hm:
            A1, W1, N1 = HOM[hm[1:]]
            fa = ('(fun _ => 1)', '(fun x => x 0)') if A1 == 1 else ('(fun x => x 0)', '(fun _ => 1)')
            fw = {1: ('(fun _ => 1)', '(fun x => x 1)', '(fun x => x 2)'), 2: ('(fun x => x 1)', '(fun _ => 1)', '(fun x => x 2)'),
                  3: ('(fun x => x 1)', '(fun x => x 2)', '(fun _ => 1)')}[W1]
            own = '(EKSL.TH.ownH .%s %d %s %s)' % (cls, N1, ' '.join(fa), ' '.join(fw))
            sset, kn, kq = 'sideSetO .%s %s' % (cls, own), 'SEHV.TubeKillH.kill%s_' + hm, 'SEHV.TubeKillH.killTube_' + hm
        elif mp:
            cg = 'SEHV.CSG.%s.' % t['chart']
            nu = getattr(mp, 'n', 6)
            sset = '%s .%s %suf %sCf %stf %sGG %sown' % ('sideSetG' if nu == 6 else 'SEHV.TubeKillN.sideSetN %d' % nu, cls, cg, cg, cg, cg, cg)
            if nu != 6:
                ks = 'K%d PK2.%s.wd PK2.%s.ts6 %s PK2.%s.cenSt PK2.%s.radN' % (t['LR'], nm, nm, a6, nm, nm)
        elif not mc:
            EX, MU, MC, MT, E2 = sp[2]
            ps, ng = (lambda v: '[%s]' % ', '.join(str(max(x, 0)) for x in v)), (lambda v: '[%s]' % ', '.join(str(max(-x, 0)) for x in v))
            pe = '%s %s %s %s' % (ps(EX), ng(EX), ps(E2), ng(E2))
            sset = 'sideSetG .%s (uS %d) (CS %d) (tS %d) gS (oS %s)' % (cls, MU, MC, MT, pe)
        else:
            own, sset, kn, kq = '(fun _ _ _ y => y)', 'sideSet .%s' % cls, 'SEHV.TubeKill4.kill%s', 'SEHV.TubeKill4.killTube'
        nu7 = getattr(mp, 'n', 6) if mp else 6
        if cutr:
            for s, n in cutr.items():
                zz = 'AB'[s]
                b0 = '(%s)' % ', '.join('(%s, %s)' % (il(p[0][1]), il(p[1][1])) for p in t['pcs'])
                pset = lambda bx: 'SEHV.Cut.pieceSetN %d .%s %s K%d PK2.%s.wd PK2.%s.ts6 %s PK2.%s.cenSt PK2.%s.radN %s' % (nu7, cls, '%s ' + ('true' if s else 'false'), t['LR'], nm, nm, b0, nm, nm, bx)
                if mp:
                    maps = '%suf %sCf %stf %sGG %sown' % (cg, cg, cg, cg, cg)
                elif not mc:
                    maps = '(uS %d) (CS %d) (tS %d) gS (oS %s)' % (MU, MC, MT, pe)
                else:
                    maps = '(fun u _ _ => u) (fun _ C _ => C) (fun _ _ t => t) (fun u _ _ => 0 < u) %s' % (own if hm else '(fun _ _ _ y => y)')
                pset2 = lambda bx: pset(bx) % maps
                bxs = lambda m: '(%s)' % ', '.join('(%s, %s)' % (il(t['pcs'][a][0][1] + M * t['pcs'][a][1][1] // (1 << e)), il(t['pcs'][a][1][1] >> e)) for a, (M, e) in enumerate(m))
                ln = [0]

                def emit(n):
                    if n[0] == 'L':
                        i, t2, x = ln[0], n[2], n[3]
                        ln[0] += 1
                        q = '%s%d' % (zz, i)
                        a62 = ' '.join('%s %s' % (il(p[0][1]), il(p[1][1])) for p in t2['pcs'])
                        z_ = [[((0, 0, 0), 0)]] * 5
                        st2 = x[4] if False else (x[4] + z_ if s == 0 else z_ + x[4])
                        cs2 = [(1, 0, 0, 0)] * 2
                        c_ = [(a, b, e, a - 1) for a, b, e, _ in x[5]]
                        cs2 = c_ + cs2 if s == 0 else cs2 + c_
                        ms = '(%s)' % ', '.join('(%s, %d)' % (il(M), e) for M, e in n[1])
                        whole = not any(e for _, e in n[1])
                        assert not whole
                        w = 'wd%s ts%s' % (q, q)
                        A.append('def wd%s : ℕ := %d\nnoncomputable def ts%s : List (ℕ × ℕ × ℕ) := [%s]' % (q, t2['wd'], q, ', '.join('(%d, %d, %d)' % tuple(o) for o in t2['ts6'])))
                        A.append('noncomputable def cen%s : List (List (ℕ × ℕ)) := [%s]\nnoncomputable def rad%s : List ℕ := [%s]' % (q, ', '.join('[(nat_lit %d, nat_lit %d)]' % tuple(c[0]) for c in t2['cenSt']), q, ', '.join('nat_lit %d' % v for v in t2['radN'])))
                        A.append('noncomputable def st%s : List (List ((ℕ × ℕ × ℕ) × ℤ)) := [%s]' % (q, ',\n  '.join('[%s]' % ', '.join('((%s, %s, %s), %s)' % (nl(mo[0]), nl(mo[1]), nl(mo[2]), zl(v)) for mo, v in o) for o in st2)))
                        A.append('noncomputable def cs%s : List (ℤ × ℤ × ℕ × ℕ) := [%s]' % (q, ', '.join('(%s, %s, %s, %s)' % (zl(a), zl(b), nl(e), nl(o)) for a, b, e, o in cs2)))
                        A.append('theorem side%s : sideOK %s st%s = true := by decide +kernel' % (q, ' '.join(il(p[1][1]) for p in t2['pcs']), q))
                        A.append('theorem cut%s : SEHV.Cut.cutOK %d K%d %s %d PK2.%s.wd PK2.%s.ts6 PK2.%s.cenSt PK2.%s.radN wd%s ts%s cen%s rad%s [%s] = true := by decide +kernel' % (q, nu7, t['LR'], ms, t2['D'], nm, nm, nm, nm, q, q, q, q, ', '.join('[%s]' % ', '.join(map(str, v)) for v in t2['dls'])))
                        tl = '%s wd%s ts%s %s st%s cen%s rad%s cs%s' % (kt, q, q, a62, q, q, q, q)
                        if mc:
                            A.append('theorem t%s : %s = true := by decide +kernel' % (q, ('testS %d %d %s (%d : Fin 3) cs%s' % (x[6], s, tl.rsplit(' ', 1)[0], K, q)) if not hm else 'testP (progH%s %d (%d : Fin 3)) (outH%s %d (%d : Fin 3)) %d %s' % (hm, x[6], K, hm, x[6], K, s, tl)))
                        else:
                            A.append('theorem t%s : %s (SEHV.CSP.%s.progF %d) (SEHV.CSP.%s.outF %d) %d %s = true := by decide +kernel' % (q, 'testP' if nu7 == 6 else 'SEHV.TubeKillN.testPN %d' % nu7, t['chart'], x[6], t['chart'], x[6], s, tl))
                        axA.extend(['#print axioms SEHV.TT.%s.t%s' % (nm, q), '#print axioms SEHV.TT.%s.cut%s' % (nm, q)])
                        T_ = 'SEHV.TT.%s.' % nm
                        if mc:
                            kk = '%s .%s %s rfl sub_K%d _ _ [] _ _ _ _ _ _ %sst%s _ _ [] [] %scs%s %sside%s %d %st%s' % (kn % zz, cls, kt, t['LR'], T_, q, T_, q, T_, q, x[6], T_, q)
                        elif nu7 == 6:
                            kk = 'SEHV.CSG.%s.killS %s rfl sub_K%d _ _ [] _ _ _ _ _ _ %sst%s _ _ [] [] %scs%s %sside%s %d %s %st%s' % (t['chart'], kt, t['LR'], T_, q, T_, q, T_, q, x[6], 'true' if s else 'false', T_, q)
                        else:
                            kk = 'SEHV.CSG.%s.killS %s rfl sub_K%d _ _ _ _ _ _ _ _ %sst%s _ _ %scs%s %sside%s %d %s %st%s' % (t['chart'], kt, t['LR'], T_, q, T_, q, T_, q, x[6], 'true' if s else 'false', T_, q)
                        dat = 'K%d %swd%s %sts%s %s %s %scen%s %srad%s' % (t['LR'], T_, q, T_, q, '%s', a62, T_, q, T_, q)
                        if mc:
                            sk = ('SEHV.TubeKillH.sideSetO .%s %s' % (cls, own) if hm else 'SEHV.TubeKill4.sideSet .%s' % cls) + (' true ' if s else ' false ') + dat % '[]' + ' [] []'
                            ty = 'O' if hm else 'P'
                        elif nu7 == 6:
                            sk, ty = 'SEHV.TubeKillG.sideSetG .%s %s%s' % (cls, maps, ' true ' if s else ' false ') + dat % '[]' + ' [] []', 'G'
                        else:
                            sk, ty = 'SEHV.TubeKillN.sideSetN %d .%s %s%s' % (nu7, cls, maps, ' true ' if s else ' false ') + (dat % '').replace('  ', ' '), 'N'
                        B.append('theorem k%s : RG.RestBoxKillAll {g | g.1 ∈ %s} :=\n  %s' % (q, sk, kk))
                        B.append('theorem b%s : SEHV.Cut.boxCut %s %s %s = true := by decide +kernel' % (q, ms, b0, bxs(n[1])))
                        B.append('theorem p%s : RG.RestBoxKillAll {g | g.1 ∈ %s} :=\n  SEHV.Cut.piece_of_cut%s K%d_lok %s %d %s %swd%s %sts%s%s %scen%s %srad%s%s _ b%s %scut%s k%s' % (
                            q, pset2(bxs(n[1])), ty, t['LR'], ms, t2['D'], a62, T_, q, T_, q, ' []' if ty != 'N' else '', T_, q, T_, q, ' [] []' if ty != 'N' else '', q, T_, q, q))
                        return 'p' + q
                    a_, b_ = emit(n[2]), emit(n[3])
                    q = 'j%s%d' % (zz, len(jn))
                    jn.append(q)
                    B.append('theorem h%s : SEHV.Cut.halve %s %s %s = true := by decide +kernel' % (q, bxs(n[1]), bxs(n[2][1]), bxs(n[3][1])))
                    B.append('theorem %s : RG.RestBoxKillAll {g | g.1 ∈ %s} :=\n  SEHV.Cut.piece_halve %s %s %s h%s %s %s' % (q, pset2(bxs(n[1])), bxs(n[1]), bxs(n[2][1]), bxs(n[3][1]), q, a_, b_))
                    return q
                jn = []

                def top(n):
                    if closed(n):
                        return [emit(n)]
                    return top(n[2]) + top(n[3]) if n[0] == 'N' else []
                nmz = top(n)
                if closed(n):
                    ch = 'PK2.' + t['chart']
                    full = ('SEHV.TubeKillH.' if hm else 'SEHV.TubeKill4.' if mc else '' if nu7 != 6 else 'SEHV.TubeKillG.') + sset + (' true ' if s else ' false ') + ks
                    B.append('theorem kill%s : RG.RestBoxKillAll {g | g.1 ∈ %s} := \n  SEHV.Cut.side%s_of_piece %s%s %s' % (zz, full, 'N7' if nu7 != 6 else ('O' if hm else 'P') if mc else 'G', '' if nu7 != 6 else 'PK2.%s.tsY %s.body %s.outB ' % (nm, ch, ch), a6, nmz[0]))
                    axB.append('#print axioms SEHV.TK.%s.kill%s' % (nm, zz))
                else:
                    axB.extend('#print axioms SEHV.TK.%s.%s' % (nm, q) for q in nmz)
        for s in (0, 1):
            if r[s][0]:
                z = 'AB'[s]
                A.append('theorem t%s : testS %d %d %s %s (%d : Fin 3) cs = true := by decide +kernel' % (z, r[s][6], s, kt, tail, K) if not hm and mc else
                         'theorem t%s : %s (SEHV.CSP.%s.progF %d) (SEHV.CSP.%s.outF %d) %d %s %s cs = true := by decide +kernel' % (z, 'testP' if getattr(mp, 'n', 6) == 6 else 'SEHV.TubeKillN.testPN %d' % mp.n, t['chart'], r[s][6], t['chart'], r[s][6], s, kt, tail) if not mc else
                         'theorem t%s : testP (progH%s %d (%d : Fin 3)) (outH%s %d (%d : Fin 3)) %d %s %s cs = true := by decide +kernel' % (z, hm, r[s][6], K, hm, r[s][6], K, s, kt, tail))
                axA.append('#print axioms SEHV.TT.%s.t%s' % (nm, z))
                if not mc:
                    continue
                B.append('theorem kill%s : RG.RestBoxKillAll {g | g.1 ∈ %s %s %s} :=\n  %s %d SEHV.TT.%s.t%s' % (
                    z, sset, 'true' if s else 'false', ks, us % (kn % z, cls, kt, t['LR'], nm, nm, nm), r[s][6], nm, z))
                axB.append('#print axioms SEHV.TK.%s.kill%s' % (nm, z))
        if not mc:
            un = '%s rfl sub_K%d _ _ _ _ _ _ _ _ _ SEHV.TT.%s.st _ _ _ _ SEHV.TT.%s.cs SEHV.TT.%s.side' % (kt, t['LR'], nm, nm, nm)
            if getattr(mp, 'n', 6) != 6:
                un = '%s rfl sub_K%d _ _ _ _ _ _ _ _ SEHV.TT.%s.st _ _ SEHV.TT.%s.cs SEHV.TT.%s.side' % (kt, t['LR'], nm, nm, nm)
            for s in (0, 1):
                if r[s][0]:
                    B.append('theorem kill%s : RG.RestBoxKillAll {g | g.1 ∈ %s %s %s} :=\n  SEHV.CSG.%s.killS %s %d %s SEHV.TT.%s.t%s' % (
                        'AB'[s], sset, 'true' if s else 'false', ks, t['chart'], un, r[s][6], 'true' if s else 'false', nm, 'AB'[s]))
                    axB.append('#print axioms SEHV.TK.%s.kill%s' % (nm, 'AB'[s]))
            if mp and r[0][0] and r[1][0] and nu != 6:
                B.append('theorem killTube : RG.RestBoxKillAll {g | g.1 ∈ SEHV.TubeKillN.tubeSetN %d .%s %suf %sCf %stf %sGG %sown %s} :=\n  %skillTube %s %d %d SEHV.TT.%s.tA SEHV.TT.%s.tB' % (
                    nu, cls, cg, cg, cg, cg, cg, ks, cg, un, r[0][6], r[1][6], nm, nm))
                axB.append('#print axioms SEHV.TK.%s.killTube' % nm)
            elif mp and r[0][0] and r[1][0]:
                B.append('theorem killTube : RG.RestBoxKillAll {g | g.1 ∈ EKSL.TM.tubeSetG (C1PD.canCls .%s) (fun p0 p1 p2 => (1 / %suf p0 p1 p2, %sCf p0 p1 p2 / %suf p0 p1 p2, %stf p0 p1 p2)) (fun p0 p1 p2 y => C1PD.wCan (%sown p0 p1 p2 y)) %sGG %s} :=\n  %skillTube %s %d %d SEHV.TT.%s.tA SEHV.TT.%s.tB' % (
                    cls, cg, cg, cg, cg, cg, cg, ks, cg, un, r[0][6], r[1][6], nm, nm))
                axB.append('#print axioms SEHV.TK.%s.killTube' % nm)
            elif r[0][0] and r[1][0]:
                B.append('theorem killTube : RG.RestBoxKillAll {g | g.1 ∈ EKSL.TM.tubeSetG (C1PD.canCls .%s) (EKSL.TSc.phiS %d %d %d) (fun s _ _ y => C1PD.wCan (EKSL.TSc.Fs %s (s : ℂ) y)) (fun s _ _ => 0 < s) %s} :=\n  SEHV.CSG.%s.killTube %s %d %d SEHV.TT.%s.tA SEHV.TT.%s.tB' % (
                    cls, MU, MC, MT, pe, ks, t['chart'], un, r[0][6], r[1][6], nm, nm))
                axB.append('#print axioms SEHV.TK.%s.killTube' % nm)
        elif r[0][0] and r[1][0]:
            B.append('theorem killTube : RG.RestBoxKillAll {g | g.1 ∈ EKSL.TC.tubeSet .%s %s %s} :=\n  %s %d %d SEHV.TT.%s.tA SEHV.TT.%s.tB' % (
                cls, own, ks, us % (kq, cls, kt, t['LR'], nm, nm, nm), r[0][6], r[1][6], nm, nm))
            axB.append('#print axioms SEHV.TK.%s.killTube' % nm)
        if mp and getattr(mp, 'big', False):
            for s in (0, 1):
                if rr[s][0]:
                    ch = 'PK2.' + t['chart']
                    dd = 'K%d PK2.%s.wd PK2.%s.ts6 PK2.%s.tsY %s PK2.%s.cenSt PK2.%s.radN %s.body %s.outB' % (t['LR'], nm, nm, nm, a6, nm, nm, ch, ch)
                    B.append('theorem kill%sO : RG.RestBoxKillAll {g | g.1 ∈ SEHV.TubeKillH.sideSetO .%s (fun _ _ _ y => EKSL.TB.Fbig y) %s %s} :=\n  SEHV.CSG.%s.toO %s %s kill%s' % (
                        'AB'[s], cls, 'true' if s else 'false', dd, t['chart'], 'true' if s else 'false', dd, 'AB'[s]))
                    axB.append('#print axioms SEHV.TK.%s.kill%sO' % (nm, 'AB'[s]))
        if mp and getattr(mp, 'canon', None):
            for s in (0, 1):
                if rr[s][0]:
                    ch, cg_ = 'PK2.' + t['chart'], 'SEHV.CSG.%s.' % t['chart']
                    ng = 'true' if s else 'false'
                    B.append('theorem kill%sC : RG.RestBoxKillAll {g | g.1 ∈ SEHV.TubeKillG.canonSet %d .%s %sr2C %sr3C %stC %sGC %sWC %s K%d PK2.%s.wd PK2.%s.ts6 %s PK2.%s.cenSt PK2.%s.radN} :=\n  %stoCanon %s K%d PK2.%s.wd PK2.%s.ts6 PK2.%s.tsY %s PK2.%s.cenSt PK2.%s.radN %s.body %s.outB kill%s' % (
                        'AB'[s], getattr(mp, 'n', 6), cls, cg_, cg_, cg_, cg_, cg_, ng, t['LR'], nm, nm, a6, nm, nm, cg_, ng, t['LR'], nm, nm, nm, a6, nm, nm, ch, ch, 'AB'[s]))
                    axB.append('#print axioms SEHV.TK.%s.kill%sC' % (nm, 'AB'[s]))
        A.append('end SEHV.TT.%s\n' % nm)
        B.append('end SEHV.TK.%s\n' % nm)
    for t in TS:
        if t['ns'] != 'PK2':
            A = [x.replace('PK2.%s.' % t['name'], '%s.%s.' % (t['ns'], t['name'])) for x in A]
            B = [x.replace('PK2.%s.' % t['name'], '%s.%s.' % (t['ns'], t['name'])) for x in B]
    if any(' : SEHV.Cut.cutOK ' in x for x in A):
        A.insert(1, 'import SEHV.TubeCutV1')
        B.insert(0, 'import SEHV.TubeCutKillV1')
    for d, H_, ax in (('TT', A, axA), ('TK', B, axB)):
        if ax:
            os.makedirs('%s/SEHV/%s' % (out, d), exist_ok=True)
            fn = '%s/SEHV/%s/%s.lean' % (out, d, xn)
            open(fn + '.tmp', 'w').write('\n'.join(H_ + ax) + '\n')
            os.replace(fn + '.tmp', fn)
    open('%s/%s.sides.tsv' % (out, xn), 'w').write('\n'.join(tab) + '\n')
    if pcsr:
        open('%s/%s.pieces.tsv' % (out, xn), 'w').write('\n'.join(pcsr) + '\n')
    print('MASSKILL', mod, 'tubes', len(tab) // 2, 'sides passed', npass, 'of', len(tab), 'cpu %.1f' % time.process_time())

if __name__ == '__main__':
    main()
