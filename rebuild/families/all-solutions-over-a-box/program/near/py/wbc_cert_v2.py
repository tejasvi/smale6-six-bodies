import os as _os; _ROOT = _os.path.abspath(__file__).rsplit('/program/', 1)[0] + '/program'
import json
import os
import subprocess
import sys
import time
from fractions import Fraction as Fr
import numpy as np

H0 = _ROOT
P = H0 + '/near'
sys.path.insert(0, H0 + '/box/snap1/kit/pk2k')
import pk2fast_v3 as PF

ROWS = H0 + '/box/snap1/rows/xgtest/rows_npapm_v1.py'
GEN = P + '/../../data/gen_NR_PM_K.json'
SETS = [(8, 5, 8, 5), (8, 5, 10, 6)]
D = 2 ** 16
cells_f, SEEDROOT, OUT, CERTDIR = sys.argv[1:5]
WK = os.path.dirname(os.path.abspath(OUT)) + '/wbc_work'
os.makedirs(WK, exist_ok=True)
os.environ['NPAPM_GEN'] = GEN
_K = {}


def kern(key, s):
    if (key, s) not in _K:
        os.environ['NPAPM_KIND'] = key
        _K[(key, s)] = PF.Kernel(ROWS, *s)
    return _K[(key, s)]


GK = json.load(open(GEN))['kinds']


def pbox(w0, w1, q0, q1, t0, t1, key='PNb'):
    kw, e = int(GK[key]['kw']), 12 // int(GK[key]['jr'])
    lo = [w0 ** kw, q0 ** e, t0]
    hi = [w1 ** kw, q1 ** e, t1]
    L = [Fr(int(np.floor(float(x) * D)) - 1, D) for x in lo]
    U = [Fr(int(np.ceil(float(x) * D)) + 1, D) for x in hi]
    assert all(L[i] <= lo[i] and U[i] >= hi[i] for i in range(3))
    p0 = [(a + b) / 2 for a, b in zip(L, U)]
    h = [(b - a) / 2 for a, b in zip(L, U)]
    return p0, h


def zeta(s):
    return np.array([complex(float(a), float(b)) for a, b in s['zeta']])


def follow(K, x0, p0, h, n=7, steps=10):
    g = np.linspace(-1, 1, n)
    U = np.array([[a, b, c] for a in g for b in g for c in g])
    tgt = p0[None, :] + U * h[None, :]
    X = np.repeat(x0[None, :], len(U), 0)
    for k in range(1, steps + 1):
        Pm = p0[None, :] + (tgt - p0[None, :]) * (k / steps)
        X, r, J = K.newton(X, Pm, 8, 1e-14)
    sv = np.linalg.svd(J, compute_uv=False)
    return X, r, sv[:, -1] / np.maximum(sv[:, 0], 1e-300), tgt


out = open(OUT, 'a')
for ln in open(cells_f):
    a = ln.split()
    if len(a) < 9 or a[0].startswith('#'):
        continue
    cid, slot = a[0], a[7]
    w0, w1, q0, q1, t0, t1 = [Fr(x) for x in a[1:7]]
    want = a[8].split(',')
    sj = '%s/seeds_%s.json' % (WK, cid)
    if not os.path.exists(sj):
        ts = time.time()
        r = subprocess.run([sys.executable, '-I', P + '/py/pmc_seeds_v2.py', 'cellauto', GEN, '%s/%s/start_*.json' % (SEEDROOT, slot)]
                           + a[1:7] + [sj], capture_output=True, text=True, timeout=600)
        print('seeds %s rc %d %.0f s' % (cid, r.returncode, time.time() - ts), flush=True)
    S = json.load(open(sj))
    byk = {(s['key'], int(s['idx'])): s for s in S['seeds']}
    if want == ['ALL']:
        want = ['%s%d' % (s_['key'], int(s_['idx'])) for s_ in S['seeds']]
    done = set()
    for kx in want:
        key = kx.rstrip('0123456789')
        idx = int(kx[len(key):])
        p0f, hf = pbox(w0, w1, q0, q1, t0, t1, key)
        p0 = np.array([float(x) for x in p0f])
        h = np.array([float(x) for x in hf])
        if (key, idx) not in byk:
            out.write(json.dumps(dict(cell=cid, zero=kx, rc='NO_SEED')) + '\n')
            continue
        res = dict(cell=cid, zero=kx, p0=[str(x) for x in p0f], H=[str(x) for x in hf])
        x = None
        for s in SETS:
            K = kern(key, s)
            ts = time.time()
            x, rr = K.zero(p0, zeta(byk[(key, idx)]))
            try:
                R = K.cell(p0, h, x, certout=True)
            except Exception as e:
                R = dict(rc='EXC', worst=np.inf, why=('%s: %s' % (type(e).__name__, e))[:80])
            res['set_%d%d%d%d' % s] = dict(rc=(R['rc'] if R['rc'] == 'EXC' else int(R['rc'])), worst=(None if not np.isfinite(R.get('worst', np.inf)) else float(R['worst'])),
                                           why=R.get('why', ''), secs=round(time.time() - ts, 2), res0=rr)
            if R['rc'] == 0:
                cd = os.path.join(CERTDIR, cid)
                os.makedirs(cd, exist_ok=True)
                json.dump(R['cert'], open(os.path.join(cd, 'cert_%s.json' % kx), 'w'))
                res['cert'] = os.path.join(cd, 'cert_%s.json' % kx)
                break
        res['xabs'] = float(np.max(np.abs(x)))
        out.write(json.dumps(res) + '\n')
        out.flush()
        print(json.dumps(res), flush=True)
out.close()
