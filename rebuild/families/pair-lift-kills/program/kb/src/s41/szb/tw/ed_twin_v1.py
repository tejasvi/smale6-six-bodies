""
import json, os, sys
from fractions import Fraction as Fr
A = '@KIT@/kb/src/'; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); AV = sys.argv; sys.argv = ['x']
import ec_twin_v1 as EC  # noqa: E402
sys.argv = AV; EB, E10, E8, E7, S, G, T, Z = EC.EB, EC.E10, EC.E8, EC.E7, EC.S, EC.G, EC.T, EC.Z; EM, LW, NEVER1, q = EC.EM, EC.LW, EC.NEVER1, E10.q
J = json.load(open(os.environ.get('PROGJSON4') or next(p for p in (os.path.join(HERE, 'prog_PrgV4.json'), A + 's41/szb/ec/prog_PrgV4.json') if os.path.exists(p)))); NM = J['names']
PG = {sg: [dict(slot=s['slot'], kind=s['kind'], x=s['x'] if s['kind'] == 'rcp' else EB.tr(s['x'], sg)) for s in J['steps']] for sg in (1, -1)}
OLD = {'A': 0, 'B': 1, 'Dn': 29, 'nu': 31, 'Lam': 32, 'N': 50, 'D2': 82, 'U': 107, 'Kx': 108, 'Zs': 109}; OLQ = {'Zc': 173, 'a0': 183, 'a1': 184, 'a2p': 185, 'a2m': 186, 'b1': 187, 'b2': 188, 'b3': 189}


def onerun(K, O, e9, sg, sb, on):
    st = PG[sg]; ref = {i: Z.cen(K, z) for i, z in enumerate(e9)}
    try: Z.EL.run_pt(st, ref); gr = Z.GR.grade_lean(st, 9, ref, ix={i: 0 for i in range(9)}); kins, regof = Z.KC.compile_prog(gr['gsteps'], 9); rg, f, ff = Z.TW.run_kins(K, O, list(e9), [tuple(x) for x in kins])
    except Exception as ex: return 'run %r' % ex, 'run', None, None, None  # noqa: BLE001
    exl = [int(v) for v in gr['exlist']]; wt = lambda i: (lambda r: [abs(x) / max(1e-300, abs(r[0])) for x in r[1:]])(E7.lin3(K, O, rg, i))  # noqa: E731
    if not f: inv = {v: k for k, v in (regof.items() if isinstance(regof, dict) else enumerate(regof))}; nm = next((n for n, k in NM.items() if k == inv.get(ff[2])), '?'); return 'division ' + nm, 'division', wt(ff[2]), None, None
    first = sb is None; R, H, ro = {}, {}, {}
    for n in list(OLD) + (list(OLQ) if on else []) + (['os', 'ra'] if first else []): k = NM[n]; r, H[k] = E8.rect(K, O, gr, regof, rg, k); ro[n] = tuple(Fr(x) for x in r)
    for n, r in ro.items(): R[OLD.get(n, OLQ.get(n, {'os': 112, 'ra': 113}.get(n)))] = r
    no0 = lambda a: a[0] > 0 or a[1] < 0 or a[2] > 0 or a[3] < 0  # noqa: E731
    D = dict(exl=exl, shs=[int(x) for x in gr['shs']], rows=[(int(regof[k]),) + tuple(int(x) for x in H[k]) for k in H])
    if not no0(R[29]): return 'Dn', 'Dn', wt(regof[NM['Dn']]), None, None
    if first:
        r = R[112]
        if r[0] <= 1: return 's', 's', [0, 0, 1], None, None
        sl, sh = EM.sqrt_lo(r[0] - 1), EM.sqrt_hi(r[1] - 1)
        if not EM.s_ok(r, sl, sh): return 's bounds', 's', [0, 0, 1], None, None
        sb = (Fr(sl), Fr(sh))
    if R[31][2] > 0 or R[31][3] < 0 or R[31][1] <= 0: return None, 'nuNo', None, dict(D, kind='nuNo', sb=sb), R
    if not no0(R[82]): return 'D2', 'D2', wt(regof[NM['D2']]), None, None
    X, T1, d = EB.data(R, sb[0], sb[1], on)
    if X is None:
        lab = int(T1.split(' ')[1]) if T1.startswith('label') else 0
        try: w, _, _ = E7.weights(K, O, rg, regof, exl, NM, lab)
        except Exception: w = None  # noqa: BLE001
        return str((T1, d)), 'tau %.3g' % d, w, None, R
    return None, 'ED', None, dict(D, kind='EB', ep=X['ep'], T=T1, d=d, sb=sb), R


def leaf(KM, K, O, env, path, sg):
    e9 = [T.ccast(KM, K, z) for z in env[:9]]; why, how, w, D, R = onerun(K, O, e9, sg, None, True)
    if why is not None: return None, why, w
    sl, sh = D['sb']; lab = [int(x) for x in LW.lawLbl(R[113], EM.ryof(R[113], sl, sh), LW.uMix1(sl, sh), sl, sh)]; subs = [(0, D)]
    for ch in lab:
        if ch in NEVER1 or (ch == 31 and sh < 1): continue
        if ch & 18 != 18: return None, 'law %d' % ch, [.1, .1, 1]
        if any(k == ch & 5 for k, _ in subs): continue
        f9 = list(e9)
        if ch & 4: f9[2] = T.cneg(f9[2])
        if ch & 1: f9[3] = T.cneg(f9[3])
        why, h2, w, D2, _ = onerun(K, O, f9, sg, (sl, sh), not (ch & 4))
        if why is not None: return None, 'choice %d: %s' % (ch, why), w or [1, 1, 1]
        subs.append((ch & 5, D2)); how += '+%d' % (ch & 5)
    nb = sum(1 for _, D in subs for x in D.get('d', []) for b, k in x['segs'] if k[0] == 'B') + sum(x['tl'][0] == 'B' for _, D in subs for x in D.get('d', []))
    return ['D', '{ path := [%s], sl := %s, sh := %s, subs := [%s] }' % (', '.join('(%d, %s)' % (a, 'true' if u else 'false') for a, u in path), q(sl), q(sh), ', '.join('(%d, %s)' % (k, EB.runtext(D)) for k, D in subs))], '%s B%d' % (how, nb), None


def leaf_all(KM, K, O, env, path, sg):
    t3 = S.leaf(KM, K, O, env, [[a, bool(u)] for a, u in path], sg)
    if t3[0]: return ['S', t3[0]], 'S no legal' if t3[2] == 'sign' else 'S sizes', None
    r = EC.leaf(KM, K, O, env, path, sg)
    if r[0] is not None: return r
    b = leaf(KM, K, O, env, path, sg); return b if b[0] is not None else (None, 'C %s | D %s' % (r[1], b[1]), b[2] or r[2])
