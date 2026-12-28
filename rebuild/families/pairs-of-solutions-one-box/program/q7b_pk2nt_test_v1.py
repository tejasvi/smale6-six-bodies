#!/usr/bin/env python3
"""q7b_pk2nt_test_v1"""


import json
import os
import pickle
import gzip
import subprocess
import sys
import time

import numpy as np

KP = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
FL = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
ROWS = os.environ.get('N3B_ROWS', '')
BANDS = os.environ.get('N3B_BANDS', '')
if os.environ.get('N3B_EXTRA'):
    sys.path.append(os.environ['N3B_EXTRA'])
RECS = {}
EBOX = [(0.0, 0.25), (0.0, 0.125), (0.25, 0.5), (0.5, 1.0)]
for q in (FL, KP):
    if q not in sys.path:
        sys.path.insert(0, q)
import pk2fast_v2 as F

ONE = 2.0 ** 96
U20 = 2.0 ** -20


def members(w, sep=0):
    r0, r1 = w[0], w[1]
    disc = np.sqrt(r1 * r1 + 4 * r0)
    out = []
    for z in ((r1 + disc) / 2, (r1 - disc) / 2):
        f, m = [], 0
        for j in range(6):
            if j == sep:
                f.append(z)
            else:
                f.append(w[2 + 2 * m] + w[3 + 2 * m] * z)
                m += 1
        out.append(f)
    return out


def SC(v):
    v2 = v * v
    return v * (402 - 165 * v2 + 19 * v2 * v2) / 256, (1 - v2) * (256 - 55 * v2) / 256


def band(root, e):
    rows = [ln.rstrip('\n').split('\t') for ln in open(BANDS)]
    pts = sorted((float(r[1]), float(r[3]), float(r[4])) for r in rows[1:] if r[0] == root)
    for (e0, s0, v0), (e1, s1, v1) in zip(pts, pts[1:]):
        if e0 <= e <= e1:
            t = (e - e0) / (e1 - e0) if e1 > e0 else 0.0
            return s0 + t * (s1 - s0), v0 + t * (v1 - v0)
    return pts[-1][1], pts[-1][2]


def r20(x):
    return round(x / U20) * U20


def main():
    out = os.path.abspath(sys.argv[1])
    roots = sys.argv[2].split(',') if len(sys.argv) > 2 else ['D00', 'D24']
    sets = [tuple(int(a) for a in t.split(',')) for t in (sys.argv[3] if len(sys.argv) > 3 else '6,3,8,4;8,3,10,6;10,4,12,8').split(';')]
    ebox = [tuple(float(a) for a in t.split(':')) for t in sys.argv[4].split(',')] if len(sys.argv) > 4 else EBOX
    os.makedirs(out, exist_ok=True)
    fo = open(os.path.join(out, 'pk2nt_v1.jsonl'), 'a')
    for root in roots:
        t0 = time.time()
        recp, sh, vh = RECS[root]
        d = pickle.load(gzip.open(recp, 'rb'))
        c = [x / ONE for x in d['cs']]
        cs = complex(*d['cshift']) / ONE
        U2, V3 = [complex(*u) if isinstance(u, (list, tuple)) else complex(u) for u in d['upins']]
        S, C = SC(c[2])
        zs = []
        for z in members(d['w0']):
            z = [z[0] + cs] + list(z[1:])
            zs.append(np.array([U2, V3] + z + [-4 * S / 3, 4 * C / 3], dtype=complex))
        res0 = [float(np.max(np.abs(np.array(F.G.load_rows(ROWS).rows(list(x), c), dtype=complex)))) for x in zs]
        wv = (zs[0] - zs[1]) / 2
        J = int(np.argmax(np.abs(wv)))
        rp = os.path.join(out, 'rows_NTP_%s.py' % root)
        if not os.path.exists(rp):
            subprocess.run([sys.executable, '-I', '-B', os.path.join(KP, 'mk_pair_rows_v1.py'), ROWS, '10', str(J), rp], check=True)
        cz = (zs[0] + zs[1]) / 2
        vv = wv / wv[J]
        start = np.array(list(cz) + [vv[j] for j in range(10) if j != J] + [wv[J] ** 2], dtype=complex)
        print('%s record centre e %.4f s %.6f v %.6f: NT rows at both members %.1e %.1e; |A-B|/2 per unknown %s; J %d' % (
            root, c[0], c[1], c[2], res0[0], res0[1], ' '.join('%.2e' % a for a in np.abs(wv)), J), flush=True)
        KK = {}

        def ker(L):
            if L not in KK:
                KK[L] = F.Kernel(rp, *L)
            return KK[L]
        K0 = ker(sets[0])
        x0, r0 = K0.zero(np.array(c), start)
        print('%s pair Newton at the record centre: res %.1e, D %.3e%+.3ej' % (root, r0, x0[-1].real, x0[-1].imag), flush=True)
        for (elo, ehi) in ebox:
            em = (elo + ehi) / 2
            sb, vb = band(root, em)
            p0 = np.array([r20(em), r20(sb), r20(vb)])
            H = [r20((ehi - elo) / 2), sh, vh]
            xx = x0
            pc = np.array(c)
            for t in np.linspace(0, 1, 17)[1:]:
                xx, rr = K0.zero(pc + t * (p0 - pc), xx)
            line = []
            for L in sets:
                tt = time.time()
                try:
                    r = ker(L).cell(list(p0), list(H), xx)
                except np.linalg.LinAlgError:
                    r = dict(rc=2, worst=np.inf, why='singular')
                q = dict(root=root, e=[elo, ehi], p0=list(map(float, p0)), H=list(map(float, H)), L=list(L), rc=int(r['rc']),
                         worst=float(r['worst']) if np.isfinite(r['worst']) else None, why=r.get('why'), Amax=r.get('Amax'), rho=r.get('rho'),
                         secs=round(time.time() - tt, 2), J=J, newton_res=float(rr))
                fo.write(json.dumps(q) + '\n')
                fo.flush()
                line.append('%s:%s' % ('/'.join(map(str, L)), ('PASS %.3f' % q['worst']) if r['rc'] == 0 else ('rc%d %s' % (
                    q['rc'], ('%.3g' % q['worst']) if q['worst'] is not None else q['why']))))
                if r['rc'] == 0:
                    break
            print('%s e [%.3f, %.3f] centre s %.6f v %.6f (Newton res %.1e): %s' % (root, elo, ehi, p0[1], p0[2], rr, ' '.join(line)), flush=True)
        print('%s done %.1f s' % (root, time.time() - t0), flush=True)
    print('DONE', flush=True)


if __name__ == '__main__':
    main()
