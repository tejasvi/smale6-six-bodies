import json
import os
import subprocess
import sys
import time
from fractions import Fraction as Fr
import numpy as np
DEPS = os.environ.get('DEPS_ROOT', os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
for p in (os.path.join(DEPS, 'nearw/core/ptmc1'), os.path.join(DEPS, 'nearw/core'),
          os.path.join(DEPS, 'nearw')):
    if os.path.isdir(p) and p not in sys.path:
        sys.path.insert(0, p)
import ptm_gen_mm_v2 as G
RB, B = G.RB, G.B
SC = 60
SEPTOL = float(os.environ.get('SEPTOL', '1e-6'))
def kind_paths(lab):
    ll = lab.lower()
    sc = os.path.join(DEPS, '../data/kinds/nk/%s' % lab)
    wd = os.path.join(DEPS, '../data/kinds/w1')
    return {
        'U': '%s_U.json' % sc,
        'L': '%s_L.json' % sc,
        'X': '%s_X.json' % sc,
        'B': '%s_B.json' % sc,
        'W': '%s/%s_W.json' % (wd, lab),
    }, ll
def load_fsys(path, nz):
    J = json.load(open(path))
    ly = B.Lay(3, 8, SC, 184)
    tup = lambda prog: [tuple(x) for x in prog]
    if 'KP' in J and J.get('KP'):
        K = RB.make_kind(ly, J['m'], tup(J['FP']), list(J['FO']), tup(J['KP']), list(J['KO']), tup(J['YP']), list(J['YO']), nz)
    else:
        K = RB.make_kind(ly, J['m'], tup(J['FP']), list(J['FO']), [], [], [('fv', 0)], [0], nz)
    return G.FSys(K, SC), J['m']
def F_vec(fs, Z, p):
    zs = [Z[:, j] for j in range(Z.shape[1])]
    pv = [np.full(Z.shape[0], complex(v)) for v in p]
    return fs.Fm(zs, pv)
def J_vec(fs, Z, p):
    zs = [Z[:, j] for j in range(Z.shape[1])]
    pv = [np.full(Z.shape[0], complex(v)) for v in p]
    return fs.Jm(zs, pv)
def newton_vec(fs, Z, p, it=12, rtol=1e-12):
    Z = np.array(Z, dtype=complex)
    ok = np.zeros(Z.shape[0], dtype=bool)
    act = np.ones(Z.shape[0], dtype=bool)
    for _ in range(it):
        idx = np.where(act)[0]
        if idx.size == 0:
            break
        Zi = Z[idx]
        try:
            dz = np.linalg.solve(J_vec(fs, Zi, p), F_vec(fs, Zi, p)[..., None])[..., 0]
        except np.linalg.LinAlgError:
            dz = np.full_like(Zi, np.nan)
        Zi = Zi - dz
        Z[idx] = Zi
        sz = np.max(np.abs(Zi), axis=1)
        sd = np.max(np.abs(dz), axis=1)
        good = np.isfinite(sd) & (sd <= rtol * np.maximum(1.0, sz))
        bad = ~np.isfinite(sd) | (sd > 1e3 * np.maximum(1.0, sz))
        ok[idx[good]] = True
        act[idx[good]] = False
        act[idx[bad]] = False
    return Z, ok
def continue_kind(fs, Z0, tau, m2, om0, om1, nsub, log):
    S = np.log2(om0 / om1)
    nst = max(1, int(np.ceil(S * nsub)))
    s_grid = np.linspace(0.0, S, nst + 1)
    Z = np.array(Z0, dtype=complex)
    Zprev = None
    sprev = None
    lost = []
    alive = np.ones(Z.shape[0], dtype=bool)
    for k in range(1, nst + 1):
        s0, s1 = s_grid[k - 1], s_grid[k]
        idx = np.where(alive)[0]
        pred = Z[idx].copy()
        if Zprev is not None:
            pred = Z[idx] + (Z[idx] - Zprev[idx]) * ((s1 - s0) / (s0 - sprev))
        p = [tau, m2, 1.0 - om0 * 2.0 ** (-s1)]
        Zn, ok = newton_vec(fs, pred, p)
        for jj in np.where(~ok)[0]:
            i = idx[jj]
            zc = Z[i].copy()
            sub_ok = True
            nsplit = 8
            for q in range(1, nsplit + 1):
                sq = s0 + (s1 - s0) * q / nsplit
                pq = [tau, m2, 1.0 - om0 * 2.0 ** (-sq)]
                zq, okq = newton_vec(fs, zc[None, :], pq, it=20)
                if not okq[0]:
                    sub_ok = False
                    break
                zc = zq[0]
            if sub_ok:
                Zn[jj] = zc
                ok[jj] = True
            else:
                lost.append((int(i), float(s1)))
                alive[i] = False
        Zprev = Z.copy()
        sprev = s0
        Z[idx[ok]] = Zn[ok]
    return Z, lost, alive
def main():
    lab, rt = sys.argv[1], int(sys.argv[2])
    tauq, m2q, tcq = Fr(sys.argv[3]), Fr(sys.argv[4]), Fr(sys.argv[5])
    outp = sys.argv[6]
    t0q = Fr(sys.argv[7]) if len(sys.argv) > 7 else Fr(15, 16)
    nsub = int(sys.argv[8]) if len(sys.argv) > 8 else 16
    assert lab in ('PM', 'MP') and t0q < tcq < 1
    t_start = time.time()
    seed_py = os.environ.get('SEED_PY', os.path.join(DEPS, 'neck/starts_neck.py'))
    ref = os.path.join(DEPS, '../data/kinds/start_%s.json' % lab)
    d2, d3 = ('1', '-1') if lab == 'PM' else ('-1', '1')
    base = None
    for t0try in (t0q, Fr(7, 8)):
        if base is not None:
            break
        if t0try >= tcq:
            continue
        bp = outp + '.base_t0_%s.json' % str(t0try).replace('/', 'o')
        env = dict(os.environ, DEPS_ROOT=DEPS, LAB=lab, D2=d2, D3=d3, E2MODE='auto', SEEDROOTS=str(rt),
                   KEEPRES=os.environ.get('KEEPRES', '1e-1'), SEEDRES=os.environ.get('SEEDRES', '1e-1'),
                   BCUT=os.environ.get('BCUT', '0.3'), WRES=os.environ.get('WRES', '1e-6'),
                   OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1', NUMEXPR_NUM_THREADS='1')
        cmd = [sys.executable, '-I', '-B', seed_py, ref, str(tauq), str(m2q), str(t0try), bp]
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=1500, env=env)
        print('base seeds t0 %s rc %d | %s' % (t0try, r.returncode, r.stdout.strip().replace('\n', ' | ')[-500:]), flush=True)
        if r.returncode == 0 and os.path.isfile(bp):
            base = (t0try, json.load(open(bp)))
    if base is None:
        print('BASE_SEEDS_FAILED', flush=True)
        sys.exit(4)
    t0q, S0 = base
    tau, m2, t0, tc = float(tauq), float(m2q), float(t0q), float(tcq)
    om0, om1 = 1.0 - t0, 1.0 - tc
    paths, _ = kind_paths(lab)
    NZ = {'L': [0, 1, 2, 3], 'X': [0, 1, 2, 3], 'B': [0, 1, 2, 3], 'W': [0, 1, 6], 'U': [0]}
    out = dict(S0)
    out['pins'] = [str(tauq), str(m2q), str(tcq)]
    out['t'] = tc
    out['cont'] = dict(t0=str(t0q), tc=str(tcq), nsub=nsub, tool='starts_continued')
    lost_all, merged_all, stats = [], [], {}
    fsU, _ = load_fsys(paths['U'], NZ['U'])
    for lab_r, R in S0['roots'].items():
        if int(lab_r) != rt:
            continue
        U2 = complex(*R['U2'])
        Zu, lostu, aliveu = continue_kind(fsU, np.array([[U2]]), tau, m2, om0, om1, nsub, None)
        Zu, oku = newton_vec(fsU, Zu, [tau, m2, tc], it=20)
        if lostu or not oku[0]:
            lost_all.append(('U', rt))
        u2c = complex(Zu[0, 0])
        out['roots'][lab_r] = dict(R, U2=[u2c.real, u2c.imag], u2=[u2c.real, u2c.imag], u3_note='u3 not continued (unused by the generator)')
        stats['U'] = dict(U2_t0=[U2.real, U2.imag], U2_tc=[u2c.real, u2c.imag])
    new_seeds = []
    for fam in ('L', 'X', 'B', 'W'):
        ss = [s for s in S0['seeds'] if s['fam'] == fam and int(s['root']) == rt]
        if not ss:
            continue
        fs, m = load_fsys(paths[fam], NZ[fam])
        Z0 = np.array([[complex(a, b) for a, b in s['z']] for s in ss], dtype=complex)
        assert Z0.shape[1] == m, (fam, Z0.shape, m)
        Z0, ok0 = newton_vec(fs, Z0, [tau, m2, t0], it=20)
        Z, lost, alive = continue_kind(fs, Z0, tau, m2, om0, om1, nsub, None)
        Z, okc = newton_vec(fs, Z, [tau, m2, tc], it=20)
        for i in range(len(ss)):
            if not alive[i] or not okc[i] or not ok0[i]:
                lost_all.append((fam, ss[i]['cls']))
        if len(ss) > 1:
            D = np.max(np.abs(Z[:, None, :] - Z[None, :, :]), axis=2)
            sc = np.maximum(1.0, np.max(np.abs(Z), axis=1))
            np.fill_diagonal(D, np.inf)
            rel = D / np.minimum(sc[:, None], sc[None, :])
            ii, jj = np.where(np.triu(rel < SEPTOL, 1))
            for a, b in zip(ii, jj):
                merged_all.append((fam, ss[a]['cls'], ss[b]['cls'], float(rel[a, b])))
            dmin = float(np.min(rel))
        else:
            dmin = float('inf')
        res = np.max(np.abs(F_vec(fs, Z, [tau, m2, tc])), axis=1)
        stats[fam] = dict(n=len(ss), maxabs=float(np.max(np.abs(Z))), min_rel_sep=dmin, max_res=float(np.max(res)))
        for i, s in enumerate(ss):
            s2 = dict(s)
            s2['z'] = [[complex(v).real, complex(v).imag] for v in Z[i]]
            s2['cont_from_t0'] = str(t0q)
            new_seeds.append(s2)
        print('fam %s: %d classes, max|z| %.3g, min rel sep %.3g, max res %.2e' % (
            fam, len(ss), stats[fam]['maxabs'], dmin, stats[fam]['max_res']), flush=True)
    out['seeds'] = new_seeds + [s for s in S0['seeds'] if int(s['root']) != rt]
    out['cont']['stats'] = stats
    out['cont']['lost'] = lost_all
    out['cont']['merged'] = merged_all
    out['cont']['secs'] = time.time() - t_start
    cnt = {}
    for s in out['seeds']:
        k = '%d%s' % (int(s['root']), s['fam'])
        cnt[k] = cnt.get(k, 0) + 1
    out['counts'] = cnt
    with open(outp + '.part', 'w') as fh:
        json.dump(out, fh)
    os.replace(outp + '.part', outp)
    print('counts %s lost %s merged %s secs %.1f' % (cnt, lost_all, merged_all[:5], out['cont']['secs']), flush=True)
    sys.exit(6 if (lost_all or merged_all) else 0)
if __name__ == '__main__':
    main()
