""
import collections, gzip, json, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); AV = sys.argv; sys.argv = ['x']
import ea_twin_v8 as E8  # noqa: E402
import ea_test_v4 as X1  # noqa: E402
sys.argv = AV; E7, S, G, T, Z, Fr = E8.E7, E8.S, E8.G, E8.T, E8.Z, E8.Fr; EM, LW = Z.EM, Z.LW; NEVER1 = {0, 1, 4, 5, 8, 9, 12, 13, 2, 10, 16, 17, 19, 22, 26, 27}
_hd0 = Z.KG3.hd_of


def hd_pad(*x):
    h = [int(v) for v in _hd0(*x)]; h[3] += 4096 + (h[3] >> 32); h[4] += 4096 + (h[4] >> 32); return tuple(h)


Z.KG3.hd_of = hd_pad
MO = int(os.environ.get('MAXOPEN', '3')); ROW1 = E8.ROWK + [112, 113]
zz = lambda n: '%d' % n if n >= 0 else '(%d)' % n  # noqa: E731
il = lambda v: '[%s]' % ', '.join(zz(int(x)) for x in v)  # noqa: E731


def q(x):
    x = Fr(x); return zz(x.numerator) if x.denominator == 1 else '%s / %d' % (zz(x.numerator), x.denominator)


def runtext(D):
    rows = '[%s]' % ', '.join('(%s)' % ', '.join(zz(int(v)) for v in r) for r in D['rows'])
    if D['kind'] == 'nuNo': return '{ exL := %s, shs := %s, rows := %s, ep := 0, T := { yl := 0, yh := 0, xl := 0, xh := 0, wl := 0, wh := 0 }, d := [] }' % (il(D['exl']), il(D['shs']), rows)
    kd = lambda k: '.E %s %s' % tuple('(%s)' % q(x) for x in k[1:3]) if k[0] == 'E' else '.%s (%s)' % (k[0], q(k[1]))  # noqa: E731
    t = '{ %s }' % ', '.join('%s := %s' % (k, q(D['T'][k])) for k in ('yl', 'yh', 'xl', 'xh', 'wl', 'wh')); d = '[%s]' % ', '.join('{ uw := %s, uy := %s, tc := %s, td := %s, segs := [%s] }' % (q(x['uw']), q(x['uy']), q(x['tc']), q(x['td']), ', '.join('(%s, %s)' % (q(b), kd(k)) for b, k in x['segs'])) for x in D['d'])
    return '{ exL := %s, shs := %s, rows := %s, ep := %s, T := %s, d := %s }' % (il(D['exl']), il(D['shs']), rows, q(D['ep']), t, d)


def onerun(K, O, e9, sg, sb):
    """(reason or None, how, weights, data, rows): one run at one sign choice; sb = (sl, sh) or None (first run: from the row of 1 + s^2)"""
    st = E8.PG[sg]; ref = {i: Z.cen(K, z) for i, z in enumerate(e9)}
    try: Z.EL.run_pt(st, ref); gr = Z.GR.grade_lean(st, 9, ref, ix={i: 0 for i in range(9)}); kins, regof = Z.KC.compile_prog(gr['gsteps'], 9); rg, f, ff = Z.TW.run_kins(K, O, list(e9), [tuple(x) for x in kins])
    except Exception as ex: return 'run %r' % ex, 'run', None, None, None  # noqa: BLE001
    exl = [int(v) for v in gr['exlist']]; wt = lambda i: (lambda r: [abs(x) / max(1e-300, abs(r[0])) for x in r[1:]])(E7.lin3(K, O, rg, i))  # noqa: E731
    if not f: return 'division', 'division', wt(ff[2]), None, None
    R, H = {}, {}; first = sb is None
    for k in (ROW1 if first else E8.ROWK): R[k], H[k] = E8.rect(K, O, gr, regof, rg, k)
    no0 = lambda a: a[0] > 0 or a[1] < 0 or a[2] > 0 or a[3] < 0  # noqa: E731
    D = dict(exl=exl, shs=[int(x) for x in gr['shs']], rows=[(int(regof[k]),) + tuple(int(x) for x in H[k]) for k in H])
    if not no0(R[29]): return 'Dn', 'Dn', wt(regof[29]), None, None
    if first:
        r = R[112]
        if r[0] <= 1: return 's', 's', [0, 0, 1], None, None
        sl, sh = EM.sqrt_lo(r[0] - 1), EM.sqrt_hi(r[1] - 1)
        if not EM.s_ok(r, sl, sh): return 's bounds', 's', [0, 0, 1], None, None
        sb = (Fr(sl), Fr(sh))
    if R[31][2] > 0 or R[31][3] < 0 or R[31][1] <= 0: return None, 'nuNo', None, dict(D, kind='nuNo', sb=sb), R
    if not no0(R[82]): return 'det', 'det', wt(regof[82]), None, None
    Q = dict(s=(sb[0], sb[1], Fr(0), Fr(0)), A=R[0], B=R[1], nu=R[31], Lam=R[32], N=R[50], P1=(tuple(x / 3 for x in R[108]), R[107], R[109]), P2=None); X, T1, d = X1.data(Q)
    if X is None or X == 'nuNo':
        lab = int(T1.split(' ')[1]) if T1 and T1.startswith('label') else 0; w, wn, L = E7.weights(K, O, rg, regof, exl, E8.NM, lab); return str((T1, d)), 'tau %.3g' % d, w, None, None
    if E8.FULL: assert X1.check(Q, X, T1, d)
    return None, 'EA', None, dict(D, kind='EA', ep=X['ep'], T=T1, d=d, sb=sb), R


def leaf(KM, K, O, env, path, sg):
    """(text or None, how, weights)"""
    t3 = S.leaf(KM, K, O, env, [[a, bool(u)] for a, u in path], sg)
    if t3[0]: return ['S', t3[0]], 'S no legal' if t3[2] == 'sign' else 'S sizes', None
    e9 = [T.ccast(KM, K, z) for z in env[:9]]; why, how, w, D, R = onerun(K, O, e9, sg, None)
    if why is not None: return None, why, w
    sl, sh = D['sb']; lab = [int(x) for x in LW.lawLbl(R[113], EM.ryof(R[113], sl, sh), LW.uMix1(sl, sh), sl, sh)]; subs = [(0, D)]
    for ch in lab:
        if ch in NEVER1 or (ch == 31 and sh < 1): continue
        if ch & 18 != 18: return None, 'law %d' % ch, [.1, .1, 1]
        if any(k == ch & 5 for k, _ in subs): continue
        f9 = list(e9)
        if ch & 4: f9[2] = T.cneg(f9[2])
        if ch & 1: f9[3] = T.cneg(f9[3])
        why, h2, w, D2, _ = onerun(K, O, f9, sg, (sl, sh))
        if why is not None: return None, 'choice %d: %s' % (ch, why), w or [1, 1, 1]
        subs.append((ch & 5, D2)); how += '+%d' % (ch & 5)
    return ['E', '{ path := [%s], sl := %s, sh := %s, subs := [%s] }' % (', '.join('(%d, %s)' % (a, 'true' if u else 'false') for a, u in path), q(sl), q(sh), ', '.join('(%d, %s)' % (k, runtext(D)) for k, D in subs))], how, None


def tree(rec, lf, DM=36, TL=600.0):
    t0 = time.time(); ks = G.kits(64, 192); K = ks[5]; O = G.C.rops(K); sg = 1 if lf == 'A' else -1; KM, OM, env = G.root_env(E8.cert(rec), ks); st = dict(n=0, open=[], kinds=collections.Counter(), dep=0); L = []

    def go(env, path):
        if len(st['open']) >= MO or time.time() - t0 > TL: st['open'].append((len(path), 'time' if time.time() - t0 > TL else 'stop', path if len(st['open']) < 4 else '')); return None
        tx, how, w = leaf(KM, K, O, env, path, sg); st['n'] += 1
        if tx is not None: st['kinds'][how] += 1; st['dep'] = max(st['dep'], len(path)); L.append(tx); return '.leaf'
        if len(path) >= DM: st['open'].append((len(path), how[:60], path)); return None
        st['kinds']['cut ' + how.split(' ')[0].split('(')[0]] += 0; ax = max((0, 1, 2), key=lambda a: w[a]) if w else min((0, 1, 2), key=lambda a: sum(1 for p in path if p[0] == a)); r = [go([G.RT.cres(KM, ax, half, z) for z in env], path + [(ax, half)]) for half in (False, True)]
        return None if None in r else '(.node %d %s %s)' % (ax, r[0], r[1])
    t = go(env, []); return dict(tree=t, leaves=L if t else [], nleaves=len(L), open=len(st['open']), first_open=st['open'][:3], runs=st['n'], depth=st['dep'], kinds={k: v for k, v in st['kinds'].items() if v}, secs=round(time.time() - t0, 1))


if __name__ == '__main__':
    lst, out, M, r, DM, TL = AV[1], AV[2], int(AV[3]), int(AV[4]), int(AV[5]), float(AV[6]); o = open(out, 'a'); NMAX = int(AV[7]) if len(AV) > 7 else 10 ** 9; k = 0
    for n, l in enumerate(gzip.open(lst, 'rt') if lst.endswith('.gz') else open(lst)):
        if n % M != r: continue
        d = json.loads(l); k += 1
        if k > NMAX: break
        try: x = tree(d.get('rec') or d, d['lift'], DM, TL)
        except Exception as ex: x = dict(open='ERROR %r' % ex)  # noqa: BLE001
        o.write(json.dumps(dict(constant=d['constant'], lift=d['lift'], **x)) + '\n'); o.flush()
