#!/usr/bin/env python3
"""write_text.py LINES ROWS OUTDIR STATUS JOBS PK=CLU5S NS=E CMAX=4 NP=1: the Lean text CLU5S.E.<stem>.d<i> out of the two lines of one datum and the rows that the search wrote for them."""
import os, sys, collections, glob, multiprocessing
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import trees_to_text as K
def RZ(): return 'Z' if K.REL[0] == 2 else 'R'
def I(n): return '(.ofNat %d)' % n if n >= 0 else '(.negSucc %d)' % (-n - 1)
certs, res, outd, stf, jbf = sys.argv[1:6]; opt = dict(x.split('=', 1) for x in sys.argv[6:]); ns = opt.get('NS', 'T1'); cmax = float(opt.get('CMAX', 4)); want = set(open(opt['ONLY']).read().split()) if 'ONLY' in opt else None; PK = opt.get('PK', 'E1L2KC'); KITS = {x[0]: x[3] for x in (l.rstrip('\n').split('\t') for l in open(opt['KITS']))} if 'KITS' in opt else {}; KP = 'MixTMKitsW192.' if opt.get('KW') == '192' else ''; KT = ' '.join(KP + x for x in ('K12', 'K6', 'K10')); LK = KP + 'K6_lok'
FILES = [f for x in res.split(',') for f in (sorted(glob.glob(x + '/*.tsv')) if os.path.isdir(x) else [x])]
def index():
    R, bad = {}, 0
    for k, fn in enumerate(FILES):
        with open(fn, 'rb') as f:
            pos = 0
            for ln in f:
                w = ln[:400].split(b'\t', 6)
                if len(w) >= 6 and ln.endswith(b'\n'):
                    nm, sd = w[0].decode(), w[2].decode()
                    if want is None or nm in want:
                        c = float(w[5].split()[1]) if w[4] == b'closed' else 1e18
                        if (nm, sd) not in R or c < R[(nm, sd)][0]: R[(nm, sd)] = (c, k, pos, len(ln))
                else: bad += 1
                pos += len(ln)
    return R, bad
def row(e):
    with open(FILES[e[1]], 'rb') as f: f.seek(e[2]); return f.read(e[3]).decode().rstrip('\n').split('\t')[-1]
def weighted(z):
    return any(z[a] == 'r' and z[a + 3] in ('p', 'y', 'h', 'q') for a in range(len(z) - 3))
def one(job):
    try: return one_(job, 1)
    except K.NeedZ: return one_(job, 2)
def one_(job, rel):
    nm, s, n, (cls, P, v1bad) = job; row_ = [nm, cls, '%.1f' % s[0] if s[0] < 1e17 else '-', '%.1f' % n[0] if n[0] < 1e17 else '-']
    op = ''.join(k for k, x in (('S', s), ('N', n)) if x[0] > 1e17)
    if op: return row_ + ['OPEN ' + op, '-', '-'], None
    t0 = nm.startswith('CLU5S.D.'); kt, lk = KT, LK; assert t0, nm
    if t0: imp, i = nm.rsplit('.', 1); mod = '%s.%s.%s.%s' % (PK, ns, imp.split('.')[2], i); c = nm; kt = lk = ''
    else: ks, i = nm.rsplit('.', 1); _, stem, mk = ks.split('.'); mod = '%s.%s.%s.%sc%s' % (PK, ns, stem, mk, i); c = 'FLW494.%s.c%s' % (ks, i); imp = 'FLW494.%s' % ks
    if 1: X = 'HDP1.Ch.m1k0.ch' if cls == '1' else 'HDP1.Ch.m3k0.ch'; p = '.two' if cls == '1' else '.three'
    cnt, o, price = collections.Counter(), [], 0
    try:
        K.ARI[:] = ['AZ', 'arZ']; K.V1BAD[0] = v1bad; ZZ = {sd: row(x).split() for sd, x in (('S', s), ('N', n))}; K.REL[0] = rel; K.RU.certs.sw, K.RU.certs.set = 0, False; TT = {sd: K.tree(ZZ[sd], cnt) for sd, x in (('S', s), ('N', n))}
        for sd, x in (('S', s), ('N', n)):
            sg = 'true' if sd == 'S' else 'false'; sw, t = TT[sd]; price += t[-1]; w = 'true' if sw else 'false'
            F = '(rwK %s %s_pc %s_h)' % (X, c, c); T = 'E1L2KT.R0.tst%s (%s).mx1 %s %s_pc %s_h' % (RZ(), X, sg, c, c) if K.REL[0] else 'U0AK.G5.tstM5 %s pt5 ptM (%s).mx1 %s %s_pc %s_h' % (K.ARI[1], X, sg, c, c); Z = 'zvK (%s).mx1 %s %s_pc %s_h' % (X, sg, c, c)
            tx, pf = K.split(sw, t, sd, F, 'p', T, Z, o, cmax)
            o.append('noncomputable def t%s : %s := %s' % (sd, 'KP E1L2KT.R0.RM%s (Fl × Nat)' % ('Z' if K.REL[0] == 2 else 'Y') if K.REL[0] else 'KP (U0AK.G5.RM5 %s PFl BRec3) (Fl × Nat)' % K.ARI[0], tx))
            o.append('theorem b%s : %s %s %s %s_pc %s_h p %s t%s loA hiA = true :=\n  show kpB %s p (%s) (%s) loA hiA t%s (idA %s) loA hiA = true from %s' % (sd, 'E1L2KT.R0.side' + RZ() if K.REL[0] else 'U0AK.G5.sideM5 %s pt5 ptM' % K.ARI[1], X, sg, c, c, w, sd, F, T, Z, sd, w, pf))
    except K.NeedZ: raise
    except (K.Bad, K.RU.Unread) as e: return row_ + ['UNREAD %s' % e, '-', '-'], None
    L = ['import CLU5S.Tub', 'import MixTMKitLok160V1'] + (['import U0AK.SegQV1'] if K.ARI[0] != 'AZ' else []) + ['import F2NG.ObjZ1'] + (['import MixTMKitLok192V1'] if KP else []) + ['import %s' % imp, '', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option exponentiation.threshold 5000', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '',
         '/-! # %s (eatfLeaf1, input 3, hD; gen5/gen_ktG_v5.py): blocks of certificate %s and their sign partners in `HDFIN.KW` on tilted boxes: %s; estimate %.0f s. Standard axioms only. -/' % (mod, nm, ' '.join('%s %d' % x for x in sorted(cnt.items())), price), '', 'namespace %s' % mod, '',
         'open C14HD (stI TD NT2 i3)\nopen VCHD (BRec3)\nopen U0AN U0AN.G F2NG HDP1 RTKC RTHD1 HDFIN MixTMKits5 FLW494 Q2AF E1L2KT', 'open RCLOC.EdgeW (MPos)', '',
         'noncomputable def p : List KL2.CP := %s_p' % c] + o
    L += ['theorem kl : RTKC.len6 p = true := by decide +kernel',
          'theorem kw (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) : InKW %s (CLU5S.tubS %s %s_pc %s_h p) :=' % (p, X, c, c),
          '  CLU5S.tubS_InKW%s hEq %s kl bS bN' % (RZ(), X), '', 'end %s' % mod, '', '#print axioms %s.kw' % mod, '']
    f = os.path.join(outd, mod.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(f), exist_ok=True); tx = '\n'.join(L).replace('@KT@', kt).replace('@LK@', lk); open(f + '.part', 'w').write(tx); os.replace(f + '.part', f)
    return row_ + ['OK', mod + '.kw', mod], (mod, price, len(tx))
def main():
    R, bad = index(); names = sorted({a for a, _ in R}); D = {}
    for fn in certs.split(','):
        for ln in open(fn):
            nm = ln.split(' ', 1)[0]
            if nm not in D and (nm, 'S') in R or (nm, 'N') in R and nm not in D:
                w = ln.split(); assert w[3] == '6'; p = [int(x) for x in w[18:]]; assert len(p) == 432
                D[nm] = (w[2], [(p[72 * a:72 * a + 35], p[72 * a + 35:72 * a + 70], p[72 * a + 70], p[72 * a + 71]) for a in range(6)], int(w[8]) < int(w[11]))
    N = (1e18, 0, 0, 0); mx = float(opt.get('MAXP', 1e17)); J = [(nm, R.get((nm, 'S'), N), R.get((nm, 'N'), N), D[nm]) for nm in names]; J = [j for j in J if max(j[1][0], j[2][0]) > 1e17 or j[1][0] + j[2][0] <= mx]
    if int(opt.get('LIMIT', 0)): J = [j for j in J if max(j[1][0], j[2][0]) < 1e17][:int(opt['LIMIT'])]
    J.sort(key=lambda j: -min(j[1][0] + j[2][0], 1e6)); st, jobs, tot = [], [], collections.Counter()
    with multiprocessing.get_context('fork').Pool(int(opt.get('NP', 8))) as P:
        for r, j in P.imap_unordered(one, J, chunksize=1):
            st.append(r); tot[' '.join(r[4].split()[:3])] += 1
            if j: jobs.append(j)
    assert len(st) == len(J), (len(st), len(J))
    open(stf, 'w').write(''.join('\t'.join(map(str, r)) + '\n' for r in sorted(st))); open(jbf, 'w').write(''.join('%s\t%.1f\t%d\n' % j for j in sorted(jobs, key=lambda x: -x[1])))
    print('files', len(FILES), 'cut lines', bad, 'certificates', len(names), 'looked at', len(J), dict(tot), 'modules', len(jobs), 'price h %.1f' % (sum(j[1] for j in jobs) / 3600), 'GB %.2f' % (sum(j[2] for j in jobs) / 1e9), 'largest %.0f' % max([j[1] for j in jobs] or [0]))
if __name__ == '__main__': main()
