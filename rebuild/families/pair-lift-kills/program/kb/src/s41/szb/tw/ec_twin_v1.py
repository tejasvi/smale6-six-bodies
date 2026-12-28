""
import json, os, sys
from fractions import Fraction as Fr
A = '@KIT@/kb/src/'; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); AV = sys.argv; sys.argv = ['x']
import eb_twin_v2 as EB  # noqa: E402
sys.argv = AV; E10, E8, E7, X1, S, G, T, Z = EB.E10, EB.E8, EB.E7, EB.E10.X1, EB.S, EB.G, EB.T, EB.Z; EM, LW, NEVER1 = E10.EM, E10.LW, E10.NEVER1; q = E10.q
PJ = next(p for p in (os.environ.get('PROGJSON3'), os.path.join(HERE, 'prog_PrgV3.json'), A + 's41/szb/ec/prog_PrgV3.json') if p and os.path.exists(p)); J = json.load(open(PJ)); NM = J['names']
PG = {sg: [dict(slot=s['slot'], kind=s['kind'], x=s['x'] if s['kind'] == 'rcp' else EB.tr(s['x'], sg)) for s in J['steps']] for sg in (1, -1)}
SL = dict(A=0, B=1, Dn=29, nu=31, Lam=32, N=50, D2=78, U=104, Kx=105, Zs=106, os=107, ra=108); assert all(NM[k] == v for k, v in SL.items()) and len(J['steps']) == 100
ROWK = [0, 1, 29, 31, 32, 50, 78, 104, 105, 106]; ROW1 = ROWK + [107, 108]


def onerun(K, O, e9, sg, sb):
    """(reason or None, how, weights, data, rows): one run at one sign choice; sb = (sl, sh) or None (first run)"""
    st = PG[sg]; ref = {i: Z.cen(K, z) for i, z in enumerate(e9)}
    try: Z.EL.run_pt(st, ref); gr = Z.GR.grade_lean(st, 9, ref, ix={i: 0 for i in range(9)}); kins, regof = Z.KC.compile_prog(gr['gsteps'], 9); rg, f, ff = Z.TW.run_kins(K, O, list(e9), [tuple(x) for x in kins])
    except Exception as ex: return 'run %r' % ex, 'run', None, None, None  # noqa: BLE001
    exl = [int(v) for v in gr['exlist']]; wt = lambda i: (lambda r: [abs(x) / max(1e-300, abs(r[0])) for x in r[1:]])(E7.lin3(K, O, rg, i))  # noqa: E731
    if not f: return 'division', 'division', wt(ff[2]), None, None
    R, H = {}, {}; first = sb is None
    for k in (ROW1 if first else ROWK): R[k], H[k] = E8.rect(K, O, gr, regof, rg, k)
    no0 = lambda a: a[0] > 0 or a[1] < 0 or a[2] > 0 or a[3] < 0  # noqa: E731
    D = dict(exl=exl, shs=[int(x) for x in gr['shs']], rows=[(int(regof[k]),) + tuple(int(x) for x in H[k]) for k in H])
    if not no0(R[29]): return 'Dn', 'Dn', wt(regof[29]), None, None
    if first:
        r = R[107]
        if r[0] <= 1: return 's', 's', [0, 0, 1], None, None
        sl, sh = EM.sqrt_lo(r[0] - 1), EM.sqrt_hi(r[1] - 1)
        if not EM.s_ok(r, sl, sh): return 's bounds', 's', [0, 0, 1], None, None
        sb = (Fr(sl), Fr(sh))
    if R[31][2] > 0 or R[31][3] < 0 or R[31][1] <= 0: return None, 'nuNo', None, dict(D, kind='nuNo', sb=sb), R
    if not no0(R[78]): return 'D2', 'D2', wt(regof[78]), None, None
    if not no0(R[32]): return 'Lam', 'Lam', wt(regof[32]), None, None
    Q = dict(s=(sb[0], sb[1], Fr(0), Fr(0)), A=R[0], B=R[1], nu=R[31], Lam=R[32], N=R[50], P1=(tuple(x / 3 for x in R[105]), R[104], R[106]), P2=None); X, T1, d = X1.data(Q)
    if X is None or X == 'nuNo':
        lab = int(T1.split(' ')[1]) if T1 and T1.startswith('label') else 0; w, wn, L = E7.weights(K, O, rg, regof, exl, NM, lab); return str((T1, d)), 'tau %.3g' % d, w, None, None
    if E8.FULL: assert X1.check(Q, X, T1, d)
    return None, 'EC', None, dict(D, kind='EA', ep=X['ep'], T=T1, d=d, sb=sb), R


def leaf(KM, K, O, env, path, sg):
    e9 = [T.ccast(KM, K, z) for z in env[:9]]; why, how, w, D, R = onerun(K, O, e9, sg, None)
    if why is not None: return None, why, w
    sl, sh = D['sb']; lab = [int(x) for x in LW.lawLbl(R[108], EM.ryof(R[108], sl, sh), LW.uMix1(sl, sh), sl, sh)]; subs = [(0, D)]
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
    return ['C', '{ path := [%s], sl := %s, sh := %s, subs := [%s] }' % (', '.join('(%d, %s)' % (a, 'true' if u else 'false') for a, u in path), q(sl), q(sh), ', '.join('(%d, %s)' % (k, E10.runtext(D)) for k, D in subs))], how, None


def leaf_all(KM, K, O, env, path, sg):
    """S (sizes), C (keEC), then B (keEB) where a label is left"""
    t3 = S.leaf(KM, K, O, env, [[a, bool(u)] for a, u in path], sg)
    if t3[0]: return ['S', t3[0]], 'S no legal' if t3[2] == 'sign' else 'S sizes', None
    r = leaf(KM, K, O, env, path, sg)
    if r[0] is not None or not (str(r[1]).startswith("('label") or str(r[1]).startswith('choice')): return r
    b = EB.leaf(KM, K, O, env, path, sg); return b if b[0] is not None else r
