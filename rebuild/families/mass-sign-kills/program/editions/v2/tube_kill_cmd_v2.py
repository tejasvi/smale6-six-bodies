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
import tube_forms_v1 as TF
CN = {'Mix1': (0, 'mix1'), 'Mx2': (1, 'mix2'), 'Mix3': (2, 'mix3')}
S = 64
GR = np.array([(a, b, d) for a in np.linspace(-1, 1, 5) for b in np.linspace(-1, 1, 5) for d in np.linspace(-1, 1, 5)])

def monos(d):
    return [(i, j, n - i - j) for n in range(d + 1) for i in range(n + 1) for j in range(n + 1 - i)]

VM = {d: np.array([[np.prod([z[i] ** m[i] for i in range(3)]) for m in monos(d)] for z in GR]) for d in (1, 2, 3, 4)}

def parse(path):

    T = open(path).read()
    ev = lambda s: eval(s, {'__builtins__': {}})
    out = []
    for m in re.finditer(r'^namespace PK2\.(\S+)\n(.*?)^end PK2\.\1$', T, re.M | re.S):
        b = m.group(2)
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
        out.append(dict(name=m.group(1), wd=int(re.search(r'^def wd : \S+ := (\d+)', b, re.M).group(1)), ts6=lst('ts6'), radN=lst('radN'), pcs=lst('pcs'), cenSt=lst('cenSt'),
                        par=lst('parSt'), LR=int(k.group(1)), chart=ch.group(1) if ch else '?'))
    return out

def tube(t):

    m = re.fullmatch(r'ChartSP1R0Pl(Mix1|Mx2|Mix3)V1', t['chart'])
    pc = t['pcs']
    if not m or any(t['par']) or [[e[0] for e in p] for p in pc] != [[(0, 0, 0), (1, 0, 0)], [(0, 0, 0), (0, 1, 0)], [(0, 0, 0), (0, 0, 1)]] or t['LR'] not in (6, 8, 10, 12):
        return [(False, 'CHART_NOT_COVERED', 0, (0, 0), None, None, 0)] * 2
    K = CN[m.group(1)][0]
    KR = MT.mk_kit(t['LR'], S, 192)
    IR = XT.MixI(KR)
    OR = XT.XOpsG(IR, 10)
    cen = [XT.gdataX(KR, t['wd'], t['ts6'], st) for st in t['cenSt']]
    env = [XT.gwiden(cen[j], t['radN'][j] + t['radN'][6 + j]) for j in range(6)]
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
    ND = [TF.forms(y, p, K, f) for f in range(4)]
    rat = ND[0][0] / ND[0][1]

    pick = [q for q in range(len(GR)) if all(v in (-1, 0, 1) for v in GR[q])]
    yk, pk = [v[pick] for v in y], [v[pick] for v in p]
    noise = np.zeros((4, 2, len(pick)))
    for j in range(6):
        rj = (t['radN'][j] + t['radN'][6 + j]) / 2 ** S
        ee = 1e-6 * np.abs(yk[j])
        z = list(yk)
        z[j] = yk[j] + ee
        for f in range(4):
            a, b = TF.forms(z, pk, K, f)
            for w, (v1, v0) in enumerate(((a, ND[f][0][pick]), (b, ND[f][1][pick]))):
                noise[f, w] += np.abs(v1 - v0) / ee * rj / np.abs(v0)
    noise = np.nan_to_num(noise, nan=1e9, posinf=1e9).max(axis=2).sum(axis=1)
    order = [int(f) for f in np.argsort(noise * np.array([.7, 1, 1, 1]))[:2]]
    res = []
    z0 = [[((0, 0, 0), 0)]] * 5
    n = len(GR)
    for side in (0, 1):
        ra = -rat if side else rat
        f = np.angle(ra * np.exp(-1j * np.angle(ra[62]))) + np.angle(ra[62])
        ph = (math.degrees(f.min()), math.degrees(f.max()))
        if not np.all(np.isfinite(ra)) or f.min() * f.max() <= 0 or np.abs(f).max() >= 1.999 * math.pi:
            res.append((False, 'RATIO_CAN_BE_POSITIVE', 0, ph, None, None, 0))
            continue
        best = (9e9, None, None, 0)
        for fo, dR, lam in [(f, a, b) for f in order for a, b in ((2, .5), (2, .25), (3, .25), (2, .12), (3, .12))]:
            N, D = ND[fo]
            Q, outs = TF.prog(G, K, fo)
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
        res.append((best[0] < 1, 'ok' if best[0] < 1 else 'ENCLOSURE', best[0], ph, best[1], best[2], best[3]))
    return res

def main():
    src, mod, out = sys.argv[2:5]
    xn = sys.argv[5] if len(sys.argv) > 5 else re.sub(r'[^A-Za-z0-9_]', '_', mod.replace('PK2.', ''))
    il = lambda v: '(%d)' % v if v < 0 else '%d' % v
    zl = lambda v: '.ofNat (nat_lit %d)' % v if v >= 0 else '.negSucc (nat_lit %d)' % (-v - 1)
    nl = lambda v: 'nat_lit %d' % v
    op = 'set_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option linter.all false\n'
    A = ['import %s' % mod, 'import SEHV.TubeTestV2', '', op, '/-! # SEHV.TT.%s: kernel tests of the mass kill for the tubes of %s (seHv1 py/tube_kill_cmd_v2.py) -/' % (xn, mod), '']
    B = ['import SEHV.TubeKill4V1', 'import SEHV.TT.%s' % xn, '', op, '/-! # SEHV.TK.%s: mass kill on the whole tubes of %s (seHv1 py/tube_kill_cmd_v2.py): every end, every mass -/' % (xn, mod), '']
    axA, axB, tab, npass = [], [], [], 0
    for t in parse(src):
        t0 = time.process_time()
        r = tube(t)
        dt = time.process_time() - t0
        for s in (0, 1):
            ok, why, w, ph, _, _, fo = r[s]
            npass += ok
            tab.append('\t'.join([t['name'], 'AB'[s], 'PASS' if ok else 'OPEN', why, str(fo), '%.3f' % min(w, 9999), '%.1f' % ph[0], '%.1f' % ph[1], '%.1f' % dt, t['chart']]))
        if not (r[0][0] or r[1][0]):
            continue
        nm, kt = t['name'], 'K%d K%d_lok' % (t['LR'], t['LR'])
        K, cls = CN[re.search(r'Pl(Mix1|Mx2|Mix3)V1', t['chart']).group(1)]
        z0 = [[((0, 0, 0), 0)]] * 5
        st = [x for s in (0, 1) for x in (r[s][4] if r[s][0] else z0)]
        cs = [(a, b, e, a - 1) for s in (0, 1) for a, b, e, _ in (r[s][5] if r[s][0] else [(1, 0, 0, 0)] * 2)]
        a6 = ' '.join('%s %s' % (il(p[0][1]), il(p[1][1])) for p in t['pcs'])
        tail = 'PK2.%s.wd PK2.%s.ts6 %s st PK2.%s.cenSt PK2.%s.radN' % (nm, nm, a6, nm, nm)
        A += ['namespace SEHV.TT.%s' % nm, 'open MixHoTM.V0 MixTM5 MixTMS MixTMKitsW192 PK2 SEHV.TubeTest2', '',
              'noncomputable def st : List (List ((ℕ × ℕ × ℕ) × ℤ)) := [%s]' % ',\n  '.join('[%s]' % ', '.join('((%s, %s, %s), %s)' % (nl(mo[0]), nl(mo[1]), nl(mo[2]), zl(v)) for mo, v in x) for x in st),
              'noncomputable def cs : List (ℤ × ℤ × ℕ × ℕ) := [%s]' % ', '.join('(%s, %s, %s, %s)' % (zl(a), zl(b), nl(e), nl(x)) for a, b, e, x in cs),
              'theorem side : sideOK %s st = true := by decide +kernel' % ' '.join(il(p[1][1]) for p in t['pcs'])]
        B += ['namespace SEHV.TK.%s' % nm, 'open MixHoTM.V0 MixTM5 MixTMS MixTMKitsW192 PK2 SEHV.TubeKill4', '']
        ch = 'PK2.' + t['chart']
        ks = 'K%d PK2.%s.wd PK2.%s.ts6 PK2.%s.tsY %s PK2.%s.cenSt PK2.%s.radN %s.body %s.outB' % (t['LR'], nm, nm, nm, a6, nm, nm, ch, ch)
        us = '%s .%s %s rfl sub_K%d _ _ _ _ _ _ _ _ _ SEHV.TT.%s.st _ _ _ _ SEHV.TT.%s.cs SEHV.TT.%s.side'
        for s in (0, 1):
            if r[s][0]:
                z = 'AB'[s]
                A.append('theorem t%s : testS %d %d %s %s (%d : Fin 3) cs = true := by decide +kernel' % (z, r[s][6], s, kt, tail, K))
                axA.append('#print axioms SEHV.TT.%s.t%s' % (nm, z))
                B.append('theorem kill%s : RG.RestBoxKillAll {g | g.1 ∈ sideSet .%s %s %s} :=\n  %s %d SEHV.TT.%s.t%s' % (
                    z, cls, 'true' if s else 'false', ks, us % ('SEHV.TubeKill4.kill' + z, cls, kt, t['LR'], nm, nm, nm), r[s][6], nm, z))
                axB.append('#print axioms SEHV.TK.%s.kill%s' % (nm, z))
        if r[0][0] and r[1][0]:
            B.append('theorem killTube : RG.RestBoxKillAll {g | g.1 ∈ EKSL.TC.tubeSet .%s (fun _ _ _ y => y) %s} :=\n  %s %d %d SEHV.TT.%s.tA SEHV.TT.%s.tB' % (
                cls, ks, us % ('SEHV.TubeKill4.killTube', cls, kt, t['LR'], nm, nm, nm), r[0][6], r[1][6], nm, nm))
            axB.append('#print axioms SEHV.TK.%s.killTube' % nm)
        A.append('end SEHV.TT.%s\n' % nm)
        B.append('end SEHV.TK.%s\n' % nm)
    for d, H_, ax in (('TT', A, axA), ('TK', B, axB)):
        if ax:
            os.makedirs('%s/SEHV/%s' % (out, d), exist_ok=True)
            fn = '%s/SEHV/%s/%s.lean' % (out, d, xn)
            open(fn + '.tmp', 'w').write('\n'.join(H_ + ax) + '\n')
            os.replace(fn + '.tmp', fn)
    open('%s/%s.sides.tsv' % (out, xn), 'w').write('\n'.join(tab) + '\n')
    print('MASSKILL', mod, 'tubes', len(tab) // 2, 'sides passed', npass, 'of', len(tab), 'cpu %.1f' % time.process_time())

if __name__ == '__main__':
    main()
