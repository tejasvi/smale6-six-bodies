""
import cmath, collections, gzip, json, math, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); AV = sys.argv; sys.argv = ['x']
import ea_twin_v7 as E7  # noqa: E402
import ea_test_v3 as X1  # noqa: E402
from fractions import Fraction as Fr  # noqa: E402
sys.argv = AV; S, G, T, Z = E7.S, E7.G, E7.T, E7.Z; SC = S.SC; J = json.load(open(os.environ.get('PROGJSON') or os.path.join(HERE, 'prog_PrgV1.json'))); NM = J['names']
SL = dict(s=2, A=0, B=1, Dn=29, nu=31, Lam=32, N=50, det=82, U=107, Kx=108, Zs=109); ROWK = [0, 1, 29, 31, 32, 50, 82, 107, 108, 109]
assert all(NM[k] == v for k, v in SL.items()), {k: NM[k] for k in SL}


def tr(t, sg):
    k = t[0]
    if k == 'var': return ['var', t[1]]
    if k == 'cst': f = lambda q: sg * SC if q == 'c' else 0 if q == 0 else q[1] * SC; return ['cst', f(t[1]), f(t[2])]  # noqa: E731
    return [k] + [tr(x, sg) for x in t[1:]]


PG = {sg: [dict(slot=q['slot'], kind=q['kind'], x=q['x'] if q['kind'] == 'rcp' else tr(q['x'], sg)) for q in J['steps']] for sg in (1, -1)}; NS = len(J['steps'])
MO = int(os.environ.get('MAXOPEN', '3')); RS = float(os.environ.get('RADSC', '1')); FULL = os.environ.get('FULL', '0') == '1'


def run(KM, K, O, env, sg):
    st = PG[sg]; e9 = [T.ccast(KM, K, z) for z in env[:9]]; ref = {i: Z.cen(K, z) for i, z in enumerate(e9)}; Z.EL.run_pt(st, ref); gr = Z.GR.grade_lean(st, 9, ref, ix={i: 0 for i in range(9)}); kins, regof = Z.KC.compile_prog(gr['gsteps'], 9); rg, f, ff = Z.TW.run_kins(K, O, list(e9), [tuple(x) for x in kins]); return gr, kins, regof, rg, f, ff


def rect(K, O, gr, regof, rg, k):
    hd = Z.KG3.hd_of(K, O, rg, regof, k); return tuple(Fr(x) for x in Z.rcb(K, 0 if k < 9 else int(gr['exlist'][k]), hd)), hd


def leafE(KM, K, O, env, sg):
    """(reason or None, how, per axis weights or None, data or None)"""
    try: gr, kins, regof, rg, f, ff = run(KM, K, O, env, sg)
    except Exception as ex: return 'run %r' % ex, 'run', None, None  # noqa: BLE001
    exl = [int(v) for v in gr['exlist']]
    if not f:
        r = E7.lin3(K, O, rg, ff[2]); return 'division', 'division', [abs(x) / max(1e-300, abs(r[0])) for x in r[1:]], None
    R, H = {}, {}
    for n, k in SL.items(): R[n], H[k] = rect(K, O, gr, regof, rg, k)
    no0 = lambda q: q[0] > 0 or q[1] < 0 or q[2] > 0 or q[3] < 0  # noqa: E731
    D = dict(exl=exl, shs=[int(x) for x in gr['shs']], rows=[(int(regof[k]),) + tuple(int(x) for x in H[k]) for k in ROWK])
    if not no0(R['Dn']): r = E7.lin3(K, O, rg, regof[29]); return 'Dn', 'Dn', [abs(x) / max(1e-300, abs(r[0])) for x in r[1:]], None
    if R['nu'][2] > 0 or R['nu'][3] < 0 or R['nu'][1] <= 0: return None, 'nuNo', None, dict(D, kind='nuNo')
    if not no0(R['det']): r = E7.lin3(K, O, rg, regof[82]); return 'det', 'det', [abs(x) / max(1e-300, abs(r[0])) for x in r[1:]], None
    R['P1'], R['P2'] = (tuple(x / 3 for x in R['Kx']), R['U'], R['Zs']), None; X, T1, d = X1.data(R)
    if X is None or X == 'nuNo':
        lab = int(T1.split(' ')[1]) if T1 and T1.startswith('label') else 0; w, wn, L = E7.weights(K, O, rg, regof, exl, NM, lab); return str((T1, d)), 'tau %.3g' % d, w, None
    if FULL: assert X1.check(R, X, T1, d)
    return None, 'EA', None, dict(D, kind='EA', ep=X['ep'], T=T1, d=d, s=(R['s'][0], R['s'][1]), pieces=sum(len(x['segs']) for x in d))


def cert(rec): return dict(pc=rec['box']['pc'], h=rec['box']['h'], x0=rec['seed']['x0'], y0=rec['seed']['Y0'], rR=[int(int(x) * RS) + (RS != 1) for x in rec['radii']['rR']], rI=[int(int(x) * RS) + (RS != 1) for x in rec['radii']['rI']])


def lift(rec, lf, DM, TL):
    t0 = time.time(); ks = G.kits(64, 192); K = ks[5]; O = G.C.rops(K); sg = 1 if lf == 'A' else -1; KM, OM, env = G.root_env(cert(rec), ks); st = dict(n=0, leaves=0, open=[], kinds=collections.Counter(), dep=0); tree = []

    def go(env, path):
        if len(st['open']) >= MO or time.time() - t0 > TL: st['open'].append((len(path), 'time' if time.time() - t0 > TL else 'stop', path if len(st['open']) < 4 else '')); return
        why, how, w, D = leafE(KM, K, O, env, sg); st['n'] += 1
        if why is None:
            st['leaves'] += 1; st['kinds'][how] += 1; st['dep'] = max(st['dep'], len(path))
            if FULL: tree.append((path, D))
            return
        if len(path) >= DM: st['open'].append((len(path), why[:60], path)); return
        ax = max((0, 1, 2), key=lambda a: w[a]) if w else min((0, 1, 2), key=lambda a: sum(1 for p in path if p[0] == a))
        for half in (False, True): go([G.RT.cres(KM, ax, half, z) for z in env], path + [(ax, half)])
    go(env, []); o = dict(leaves=st['leaves'], open=len(st['open']), first_open=st['open'][:3], runs=st['n'], depth=st['dep'], kinds=dict(st['kinds']), secs=round(time.time() - t0, 1)); return (o, tree) if FULL else o


if __name__ == '__main__':
    lst, out, M, r, DM, TL = AV[1], AV[2], int(AV[3]), int(AV[4]), int(AV[5]), float(AV[6]); o = open(out, 'a'); NMAX = int(AV[7]) if len(AV) > 7 else 10 ** 9; k = 0
    for n, l in enumerate(gzip.open(lst, 'rt') if lst.endswith('.gz') else open(lst)):
        if n % M != r: continue
        d = json.loads(l); k += 1
        if k > NMAX: break
        try: x = lift(d.get('rec') or d, d['lift'], DM, TL)
        except Exception as ex: x = dict(open='ERROR %r' % ex)  # noqa: BLE001
        o.write(json.dumps(dict(constant=d['constant'], lift=d['lift'], **(x[0] if isinstance(x, tuple) else x))) + '\n'); o.flush()
