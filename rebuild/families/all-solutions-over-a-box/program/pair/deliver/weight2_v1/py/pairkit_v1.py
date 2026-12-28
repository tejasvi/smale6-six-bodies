import os as _os; _ROOT = _os.path.abspath(__file__).rsplit('/program/', 1)[0] + '/program'
import hashlib
import json
import math
import os
import subprocess
import sys
import numpy as np
sys.set_int_max_str_digits(0)
ME = os.path.dirname(os.path.abspath(__file__))
KD = os.environ.get('NPNP_KT4', (_ROOT + '/fast/deliver'))
for _p in (KD + '/pylib', KD, ME + '/pk2/pk2k', ME):
    if _p not in sys.path:
        sys.path.insert(0, _p)
import pk2fast_v3 as F
import two_v1 as TW
import plib_v1 as PB
import pkl_rec_v1 as PR
import split_fast_v1 as SF
import split_kill_v1 as SK
import light_rec_v3 as LR

HD = "set_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n"


def box_grid(lo, hi, e=20):
    pass
    from fractions import Fraction as Fr
    a = [Fr(math.floor(x * 2 ** e), 2 ** e) for x in lo]
    b = [Fr(math.ceil(x * 2 ** e), 2 ** e) for x in hi]
    return [float((x + y) / 2) for x, y in zip(a, b)], [float((y - x) / 2) for x, y in zip(a, b)]


class Kit:
    def __init__(self, rows7, kills, work, degs=(3, 1, 5, 3)):
        self.rows7, self.kills, self.names, self.degs = rows7, kills, list(kills), tuple(degs)
        os.makedirs(work, exist_ok=True)
        s = json.dumps({'rows': rows7})
        f = os.path.join(work, 'rows7_%s.json' % hashlib.sha256(s.encode()).hexdigest()[:12])
        if not os.path.exists(f):
            with open(f + '.%d' % os.getpid(), 'w') as fo:
                fo.write(s)
            os.replace(f + '.%d' % os.getpid(), f)
        os.environ['NPNP_ROWS7'] = f
        self.K = F.Kernel(os.path.join(ME, 'rows_p12t_v1.py'), *self.degs)
        self.KL = SF.Kills(kills)

    def start(self, za, zb):
        za, zb = np.array(za, complex), np.array(zb, complex)
        fl = np.concatenate([zb[:2], -zb[2:]])
        z2 = zb if np.max(abs(zb - za)) <= np.max(abs(fl - za)) else fl
        c, w = (za + z2) / 2, (za - z2) / 2
        return np.array(list(c) + [w[j] / w[6] for j in range(2, 6)] + [w[6] ** 2], complex)

    def dmin(self, sc):
        pass
        ms, c = self.K.msC, sc[:, 11]
        f = lambda U: np.stack([U[:, 0] ** a * U[:, 1] ** b * U[:, 2] ** d for a, b, d in ms], 1) @ c
        g = np.linspace(-1, 1, 17)
        U = np.array([[a, b, d] for a in g for b in g for d in g])
        v = abs(f(U))
        o = np.argsort(v)[:12]
        best = (float(v[o[0]]), U[o[0]])
        for i in o:
            u = U[i].copy()
            for _ in range(40):
                d0 = f(u[None])[0]
                J = np.array([(f((u + 1e-5 * np.eye(3)[k])[None])[0] - d0) / 1e-5 for k in range(3)])
                st = np.linalg.lstsq(np.array([J.real, J.imag]), -np.array([d0.real, d0.imag]), rcond=None)[0]
                un = np.clip(u + st, -1, 1)
                if abs(f(un[None])[0]) >= abs(d0) * (1 - 1e-6):
                    break
                u = un
            d0 = float(abs(f(u[None])[0]))
            if d0 < best[0]:
                best = (d0, u)
        return best[0], [round(float(x), 3) for x in best[1]]

    def cert(self, p0, H, X):
        X, r = self.K.zero(p0, X)
        R = self.K.cell(p0, H, X, certout=True)
        info = {'rc': int(R['rc']), 'worst': float(min(R['worst'], 9e9)), 'res': float(r)}
        if 'sc' in R:
            sc = R['sc']
            lin = sum(abs(sc[i, 11]) for i, m in enumerate(self.K.msC) if sum(m) == 1)
            info['rho'] = float(abs(sc[0, 11]) / max(lin, 1e-300))
            info['dmin'], info['at'] = self.dmin(sc)
            info['zero'] = bool(info['dmin'] < 1e-9)
        return (R['cert'] if R['rc'] == 0 else None), info

    def records(self, C, DGs=(4, 6, 8), enough=3, cap=64):
        pass
        best = None
        for DG in DGS_ok(DGs):
            T = TW.two(C, DG)
            if T is None:
                continue
            mem, n = {}, 0
            for s in (1, -1):
                C7 = T['mem'][s]
                DC, P, h, U = PR.cert_record(C7)
                b = SF.best(DC, self.KL, cap=cap)
                if b is None:
                    break
                mem[s] = dict(C7=C7, DC=DC, P=P, h=h, U=U, kill=b[0], kc=self.names.index(b[0]), parts=int(b[2]), tree=b[1], worst=float(b[3]), rect=PR.rects(DC))
                n += int(b[2])
            if len(mem) == 2 and (best is None or n < best['n']):
                best = dict(T=T, DG=DG, mem=mem, n=n)
            if best is not None and best['n'] <= enough:
                break
        return best


def DGS_ok(x):
    return [x] if isinstance(x, int) else list(x)


def hx(v):
    return 'nat_lit 0x%x' % v if v > 1 << 60 else str(v)


def pr(p):
    return '(%s, %s)' % (hx(p[0]), hx(p[1]))


def write(p, s):
    os.makedirs(os.path.dirname(p), exist_ok=True)
    if os.path.exists(p) and open(p).read() == s:
        return
    with open(p, 'w') as f:
        f.write(s)


def charts(outdir, pkg, chart, certmod, certfiles):
    pass
    r = subprocess.run([sys.executable, '-I', os.path.join(KD, 'pkl_emit_v2.py'), outdir, pkg, chart, certmod] + certfiles, capture_output=True, text=True)
    assert r.returncode == 0, ('pkl_emit_v2', r.stdout[-300:], r.stderr[-800:])


def light_two(i, cm, C, R):
    pass
    T, c = R['T'], '%s.C%d.' % (cm, i)
    msg = PB.monos(T['DG'])
    gS = (PB.enc([T['g'][m][0] for m in msg], C['wd']), PB.enc([T['g'][m][1] for m in msg], C['wd']))
    L = ['namespace Q%d' % i, 'noncomputable def T : NPNP.TD := ⟨%d, %s, %d, %d, %d, %d, %d⟩' % (T['DG'], pr(gS), T['ab'][0], T['ab'][1], T['M0'], T['gam'], T['eps'])]
    for s, x in ((1, 'P'), (-1, 'M')):
        C7 = R['mem'][s]['C7']
        L += ['noncomputable def st%s : List (List (Nat × Nat)) := [%s]' % (x, ', '.join('[%s]' % pr(st[0]) for st in C7['cen_st'])),
              'noncomputable def rd%s : List Nat := [%s]' % (x, ', '.join(hx(v) for v in C7['rinN']))]
    L += ['theorem fm : NPNP.formN 12 %sparSt %scenSt = true := by decide +kernel' % (c, c),
          'theorem two : NPNP.two12 %d %d %scenSt %srinN T stP stM rdP rdM = true := by decide +kernel' % (C['DC'], C['wd'], c, c), 'end Q%d' % i, '']
    return L


def light_rec(cm, qm, i, s, C, m, key, ph=None):
    pass
    x, c = 'P' if s > 0 else 'M', '%s.C%d.' % (cm, i)
    L = ['noncomputable def r : KT4L.Rec := ⟨nat_lit 0x%x, nat_lit 0x%x, [%s], []⟩' % (m['P'], m['h'], ',\n  '.join('nat_lit 0x%x' % u for u in m['U'])),
         'noncomputable def b : Nat := nat_lit 0x%x' % LR.pack_rect(m['rect']), '',
         'theorem cv : PKL.convOK K%d %d %d %spcs (List.replicate 7 []) %s.Q%d.st%s %s.Q%d.rd%s r = true := by decide +kernel' % (C['LR'], C['DC'], C['wd'], c, qm, i, x, qm, i, x)]
    if m['parts'] == 1:
        L += ['theorem ts : PKL.tstA %s r [KT4X.kill %s %d%s] b = true := by decide +kernel' % (key, key, m['kc'], '' if ph is None else ', ' + ph)]
    else:
        L += [SK.text(m['DC'], m['tree'], 'p', 0), 'theorem ts : KT4S.tstS %s r (KT4X.kill %s %d) p b = true := by decide +kernel' % (key, key, m['kc'])]
        if ph is not None:
            L += ['theorem tsP : PKL.tstA %s r [%s] b = true := by decide +kernel' % (key, ph)]
    return L


def heavy_link(chart, key):
    pass
    return ['theorem rows12 : NPAPK.rowsOK 12 %s.body %s.outB (NPNP.cvRows (NPNP.rowK %s)) = true := by decide +kernel' % (chart, chart, key),
            'theorem pin12 : NPNP.pinOK (NPNP.rowK %s) = true := by decide +kernel' % key]


def heavy_tube(i, chart, cm, C, name='htube', num=None):
    pass
    KRn, KMn = C['LR'], C['LM']
    d, c, bo, oo = '(monos %d) (monos %d)' % (C['DC'], C['DY']), '%s.C%d.' % (cm, i), chart + '.body', chart + '.outB'
    kf = lambda n: ('NPNP.kitF_K%d' if n in (3, 4) else 'PKL.Fast.kitF_K%d') % n
    te = 'PK2.tenv1 K%d %d %s %spcs %sparSt %slamSt 12 u' % (KRn, C['wd'], d, c, c, c)
    sy = 'progSys (12 + 3) 12 (PK2.buildProg1 12 %s) (PK2.buildOut1 12 %s) (PK2.parV2 K%d %d %s %spcs %sparSt %slamSt u)' % (bo, oo, KRn, C['wd'], d, c, c, c)
    return ['theorem %s%d : ∀ u : ℕ → ℝ, ∃ y : ℕ → ℂ,' % (name, i if num is None else num),
            '    (∀ i < 12, PK2.chartRow 12 %s %s (PK2.Xv1 12 (%s y)) (%s y) i = 0) ∧' % (bo, oo, te, te),
            '    (∀ a < 2 * 12, |zr (%s) y a - zr (%s) (PK2.cenV K%d %d (monos %d) %scenSt u) a| ≤ (%srinN.getD a 0 : ℝ) / 2 ^ K%d.S) :=' % (sy, sy, KRn, C['wd'], C['DC'], c, c, KRn),
            '  PKL.cert_htube K%d_lok K%d_lok rfl rfl %sH.hwf %sH.hout (PKL.Fast.certOK_of_F %s %s %sJ.cse %sok)' % (KRn, KMn, chart, chart, kf(KRn), kf(KMn), chart, c), '']


def heavy_ex(i, C, key, link, qm, rP, rM, tube='htube', name='exs', num=None):
    pass
    n = i if num is None else num
    return ['theorem %s%d : PKL.EncS %s %s.r ∧ PKL.EncS %s %s.r :=' % (name, n, key, rP, key, rM),
            '  NPNP.encS_pair12 %s K%d_lok rfl %s.rows12 %s.pin12 %s%d %s.Q%d.fm %s.Q%d.two %s.cv %s.cv' % (key, C['LR'], link, link, tube, n, qm, i, qm, i, rP, rM), '']


OPENS = 'open MixTM5 MixTMS MixTMKitsW192 MixHoTM.Sem MixHoTM.KG MixHoTM.Chk'
IMP_HEAVY = ['NPNP.Pair12V1', 'NPNP.KitsV1', 'PKL.CertFS', 'MixTMKitLok192V1']
