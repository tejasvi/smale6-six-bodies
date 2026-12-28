pass
import gzip, json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
import numpy as np
import pkchart_v4 as C, up_filter_v3 as UF, charts_c5_v3 as CC
ST = os.environ.get('C5START', os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'start'))
_R, _B = {}, {}

def load():
    if _R: return
    for f in ('START_C5_v1', 'START_C5_C5M2_v1'):
        for l in gzip.open(os.path.join(ST, f + '.jsonl.gz'), 'rt'):
            r = json.loads(l); k = r['label'].split('_')[0][2:]; _R.setdefault(r['cell'], {})[r['label']] = (k, int(r['rows'].split('_s')[-1][:2]), r['label'].split('_', 2)[2], [Fr(v) for v in r['c']], [Fr(v) for v in r['h']], r['x'], r['name'])
    f = os.path.join(ST, 'CELLS_v1.tsv')
    if os.path.exists(f):
        for l in open(f):
            q = l.rstrip('\n').split('\t')
            if q[0] != 'cell': _B[q[0]] = dict(sec=int(q[2]), name=q[1], lam=(Fr(q[3]), Fr(q[4])), d=(Fr(q[5]), Fr(q[6])), vu=(Fr(q[7]), Fr(q[8])))

def root5(d, up, D=8192):
    pass
    n = int((float(d) ** .2) * D)
    while Fr(n, D) ** 5 > d: n -= 1
    while Fr(n + 1, D) ** 5 <= d: n += 1
    return Fr(n, D) if not up or Fr(n, D) ** 5 == d else Fr(n + 1, D)

def box(cell):
    load(); cell = str(cell); b = dict(_B[cell]) if cell in _B else None
    if cell in _R:
        k0 = next(r for r in _R[cell].values() if r[0] == 'K0'); c, h = k0[3], k0[4]; q = dict(sec=k0[1], name=k0[6], lam=(c[0] - h[0], c[0] + h[0]), dl=(c[1] - h[1], c[1] + h[1]), vu=(c[2] - h[2], c[2] + h[2]), own=True)
        if b: q['d'] = b['d']
        return q
    b['dl'] = (root5(b['d'][0], False), root5(b['d'][1], True)); b['own'] = False; return b

def donors(sec, fam):
    pass
    load(); out = []; want = {'K0': (('K0',), 10), 'U': (('UK',), 20), 'L': (('Lb', 'Ls'), 20)}[fam]
    for c, rs in _R.items():
        q = [r for r in rs.values() if r[1] == sec and r[0] in want[0]]
        if len(q) == want[1]: out.append((c, q))
    return out

CH = {}

def chart(name, sec, st=(6, 3, 8, 6)):
    if (name, sec, st) not in CH: C.LN.set_sc(96); c = CC.c5(name, sec, st); CH[name, sec, st] = c.kernels() if c is not None else None
    return CH[name, sec, st]

def zeros(cell, fam, target, tries=6, log=None):
    pass
    b = box(cell); t = np.array([float(v) for v in target]); cand = []
    for c, q in donors(b['sec'], fam):
        p = np.array(CC.pins({'UK': 'U'}.get(q[0][0], q[0][0]), q[0][3])[0]); w = np.array([1, 1, .3]) if fam != 'U' else np.array([.2, 1, .3]); cand.append((float(np.sum(np.abs(p - t) * w)) - (1000 if c == str(cell) else 0), c, q, p))
    cand.sort(key=lambda x: x[0]); why = 'no donor'
    for _, c, q, p in cand[:tries]:
        out = []
        for k, sec, lab, pc, hc, x, _ in sorted(q, key=lambda r: r[2]):
            name = {'UK': 'U'}.get(k, k); K = chart(name, sec).KJ; z, rr = K.zero(p, np.array(CC.to_kind(name, p, [complex(*v) for v in x]))); y, r2 = UF.follow(K, p, z, t) if rr < 1e-7 else (None, 9)
            if y is None: why = '%s lost from cell %s' % (lab, c); break
            out.append((lab, name, y))
        else:
            V = [(n if n in ('Lb', 'Ls') else '', z) for _, n, z in out]; m = min((np.max(np.abs(V[i][1][2:7] - V[j][1][2:7])) / np.max(np.abs(V[i][1][2:7])) for i in range(len(V)) for j in range(i) if V[i][0] == V[j][0]), default=9)
            if m > 1e-4:
                if log: log('zeros of %s at %s from cell %s, least distance %.2g' % (fam, np.round(t, 4), c, m))
                return out
            why = 'two zeros meet on the way from cell %s (%.1g)' % (c, m)
        if log: log('   ' + why)
    raise RuntimeError('cell %s family %s: %s' % (cell, fam, why))

def zeros_L(cell, target, log=None):
    pass
    b = box(cell)
    if donors(b['sec'], 'L'):
        try: return zeros(cell, 'L', target, log=log)
        except RuntimeError as e:
            if log: log('   chart L rows: %s' % e)
    lam, vu = float(target[0]), float(target[2]); sg = min(max(float(target[1]), .34), .42); q = np.array([lam, sg, vu]); u = zeros(cell, 'U', (sg ** -2, sg ** 2 * lam ** 3, vu), log=log); fam = {}
    for lab, _, z in u: fam.setdefault('_'.join(lab.split('_')[:3]), []).append((abs(z[2]), lab, z))
    out = []
    for k, L in fam.items():
        L.sort(key=lambda x: x[0]); assert len(L) == 5, (k, len(L))
        for i, (_, lab, z) in enumerate(L):
            y = np.array(z); name = 'Ls' if i == 0 else 'Lb'; a, w = (sg ** -4, sg ** 12) if i == 0 else (sg, sg ** -3); y[2:7] = y[2:7] * a; y[7] = y[7] / w; y[1] = -(y[0]) * 0 + z[1]
            K = chart(name, b['sec']).KJ; y, rr = K.zero(q, y)
            if not rr < 1e-7: raise RuntimeError('chart change %s' % lab)
            t = np.array([float(v) for v in target]); x, r2 = UF.follow(K, q, y, t)
            if x is None: raise RuntimeError('%s lost in chart L' % lab)
            out.append((lab.replace('U_', name + '_'), name, x))
    m = min(np.max(np.abs(out[i][2][2:7] - out[j][2][2:7])) / np.max(np.abs(out[i][2][2:7])) for i in range(20) for j in range(i) if out[i][1] == out[j][1]); assert m > 1e-4, 'two zeros meet'
    if log: log('zeros of L at %s through chart U, least distance %.2g' % (np.round([float(v) for v in target], 4), m))
    return sorted(out)
