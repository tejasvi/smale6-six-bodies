import os as _os; _ROOT = _os.path.abspath(__file__).rsplit('/program/', 1)[0] + '/program'
import json
import os
import subprocess
import sys
import time
from fractions import Fraction as Fr
import numpy as np
sys.set_int_max_str_digits(0)
sys.setrecursionlimit(1000000)
H0 = _ROOT
P0 = H0 + '/near'
A2 = H0 + '/pair/deliver/two_tubes_v1/py'
GEN = P0 + '/../../data/gen_NR_PM_K.json'
RJ = _os.environ['CELL_LIB'] + '/rows_PNb.json'
if not os.path.exists(RJ):
    os.makedirs(os.path.dirname(RJ), exist_ok=True)
    json.dump({'rows': json.load(open(GEN))['kinds']['PNb']['rows']}, open(RJ, 'w'))
os.environ['NPNP_ROWS7'] = RJ
os.environ['NPNP_ROWS'] = RJ
sys.path[:0] = [A2, H0 + '/pair/py', H0 + '/pair/py/ext_pk2/pk2k', P0 + '/py']
import pk2fast_v3 as F
import pbase_v1 as B
import two_v1 as TW
sys.path[:0] = [H0 + '/fast/deliver', H0 + '/fast/deliver/pylib']
import split_fast_v1 as SF
KILLS = SF.Kills(json.load(open(GEN))['kinds']['PNb']['kills'])
import pmc_keys_v1 as KM
sys.path.append(H0 + '/fast/deliver')
import importlib.util
_sp = importlib.util.spec_from_file_location('pkl_rec_v1_m', H0 + '/fast/deliver/pkl_rec_v1.py')
PR = importlib.util.module_from_spec(_sp)
_sp.loader.exec_module(PR)
ROWS12 = A2 + '/rows_p12t_v1.py'
ROWS7 = H0 + '/pair/py/rows_p7_v1.py'
DEGS = [(3, 1, 5, 3), (6, 3, 8, 4), (8, 5, 8, 5)]
KS = {}


def kern(path, d):
    if (path, d) not in KS:
        KS[(path, d)] = F.Kernel(path, *d)
    return KS[(path, d)]


def down(x, e=16):
    import math
    return Fr(math.floor(x * 2 ** e) - 1, 2 ** e)


def up(x, e=16):
    import math
    return Fr(math.ceil(x * 2 ** e) + 1, 2 ** e)


def flip(z):
    return np.array([z[0], z[1]] + [-x for x in z[2:]], complex)


def main():
    cells_f, SEEDROOT, OUT, CERTDIR = sys.argv[1:5]
    fo = open(OUT, 'a')
    for ln in open(cells_f):
        a = ln.split()
        if len(a) < 9:
            continue
        cid, slot = a[0], a[7]
        w0, w1, q0, q1, t0, t1 = [Fr(x) for x in a[1:7]]
        fail = a[8].split(',')
        wk = os.path.join(os.path.dirname(os.path.abspath(OUT)), 'pair_work')
        os.makedirs(wk, exist_ok=True)
        sj = os.path.join(wk, 'seeds_%s.json' % cid)
        if not os.path.exists(sj):
            subprocess.run([sys.executable, '-I', P0 + '/py/pmc_seeds_v2.py', 'cellauto', GEN, '%s/%s/start_*.json' % (SEEDROOT, slot)] + a[1:7] + [sj],
                           capture_output=True, text=True, timeout=600)
        S = json.load(open(sj))
        tw = [float(Fr(x)) for x in S['target_wqt']]
        pc = np.array([tw[0] ** 6, tw[1] ** 6, tw[2]])
        bx = [(down(w0 ** 6), up(w1 ** 6)), (down(q0 ** 6), up(q1 ** 6)), (down(t0), up(t1))]
        p0 = np.array([float((x + y) / 2) for x, y in bx])
        Hh = np.array([float((y - x) / 2) for x, y in bx])
        zs = {(s['key'], int(s['idx'])): np.array([complex(float(u), float(v)) for u, v in s['zeta']]) for s in S['seeds']}
        L = {k: KM.key_to_lp1(k[0], z, tw[0], tw[1], tw[2]) for k, z in zs.items()}
        fl = []
        for f in fail:
            key = f.rstrip('0123456789')
            idx = int(f[len(key):])
            if (key, idx) in zs and (key, idx) not in fl:
                fl.append((key, idx))
        cand = []
        for x in fl:
            sc = max(1.0, float(np.max(np.abs(L[x]))))
            for y, Ly in L.items():
                if y == x:
                    continue
                d = float(np.max(np.abs(L[x] - Ly)))
                cand.append((d / sc, x, y))
        cand.sort()
        used, pairs = set(), []
        for d, x, y in cand:
            if x in used or y in used:
                continue
            used.add(x)
            used.add(y)
            pairs.append((d, x, y))
        K7 = kern(ROWS7, (6, 3, 8, 4))
        for d, x, y in pairs:
            rec = {'cell': cid, 'a': '%s%d' % x, 'b': '%s%d' % y, 'dist_lp1': d}
            if 'PNb' not in (x[0], y[0]) or any(k in ('PNa', 'PNf') for k in (x[0], y[0])):
                rec['result'] = 'NO_CHART'
                fo.write(json.dumps(rec) + '\n')
                continue
            kb, ke = (x, y) if x[0] == 'PNb' else (y, x)
            zb, _ = K7.zero(pc, zs[kb])
            e0 = zs[ke] if ke[0] == 'PNb' else KM.lp1_to_key('PNb', L[ke], tw[0], tw[1], tw[2])
            ze, _ = K7.zero(pc, e0)
            X0 = B.pair_to_cvD(list(zb), list(ze))
            t = time.time()
            for dg in DEGS:
                K = kern(ROWS12, dg)
                X, r = K.zero(p0, X0)
                try:
                    R = K.cell(p0, Hh, np.array(X, complex), certout=True)
                except Exception as ex:
                    R = {'rc': 'EXC', 'why': str(ex)[:80]}
                rec.setdefault('tries', []).append([list(dg), R['rc'] if R['rc'] == 'EXC' else int(R['rc'])])
                if R['rc'] == 0:
                    rec['degs'] = list(dg)
                    break
            rec['secs_cert'] = round(time.time() - t, 2)
            if R['rc'] != 0:
                rec['result'] = 'FAIL'
                rec['why'] = R.get('why') or str(R['rc'])
                fo.write(json.dumps(rec) + '\n')
                fo.flush()
                continue
            C = R['cert']
            best = None
            for DG in (4, 6, 8, 10):
                T = TW.two(C, DG)
                if T is None:
                    continue
                parts = 0
                ok = True
                for sgn in (1, -1):
                    b_ = SF.best(PR.cert_record(T['mem'][sgn])[0], KILLS)
                    if b_ is None or b_[3] >= 0.985:
                        ok = False
                        break
                    parts += b_[2]
                if ok and (best is None or parts < best[0]):
                    best = (parts, DG, T)
                if ok and parts == 2:
                    break
            if best is None:
                rec['result'] = 'NO_KILL'
                fo.write(json.dumps(rec) + '\n')
                fo.flush()
                continue
            parts, DG, T = best
            rec['kill_parts'] = parts
            mem = {'P': T['mem'][1], 'M': T['mem'][-1]}
            zbp, _ = K7.zero(p0, zb)
            cen = {}
            for side in ('P', 'M'):
                DCs = PR.cert_record(mem[side])[0]
                cen[side] = np.array([complex(DCs['cR'][j], DCs['cI'][j]) / 2.0 ** 80 for j in range(7)])
            pP = 'b' if np.max(np.abs(cen['P'] - zbp)) < np.max(np.abs(cen['M'] - zbp)) else 'e'
            rec['sep_PM'] = float(np.max(np.abs(cen['P'] - cen['M'])))
            cls = {'b': '%s%d' % kb, 'e': '%s%d' % ke}
            out = {'cert': C, 'two': {'DG': DG, 'g': [[list(m), list(T['g'][m])] for m in T['g']], 'ab': list(T['ab']), 'M0': T['M0'], 'gam': T['gam'], 'eps': T['eps']}, 'mem': mem,
                   'classP': cls[pP], 'classM': cls['e' if pP == 'b' else 'b'], 'cell': cid}
            cd = os.path.join(CERTDIR, cid)
            os.makedirs(cd, exist_ok=True)
            pf = os.path.join(cd, 'pair_%s_%s.json' % (cls['b'], cls['e']))
            json.dump(out, open(pf, 'w'))
            rec.update({'result': 'PASS', 'file': pf, 'DG': DG, 'classP': out['classP'], 'classM': out['classM']})
            fo.write(json.dumps(rec) + '\n')
            fo.flush()


if __name__ == '__main__':
    main()
