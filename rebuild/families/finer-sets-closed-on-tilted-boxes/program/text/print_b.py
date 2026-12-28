"""print_b.py LINES ROWS OUT STATUS JOBS NS=.. [PK=..] DATA=.. : the Lean text of one set out of the two rows of its search (form b)."""
import os, sys, re, collections, glob, multiprocessing
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tree_b as K
def I(n): return '(.ofNat %d)' % n if n >= 0 else '(.negSucc %d)' % (-n - 1)
def Z(n): return '%d' % n if n >= 0 else '(%d)' % n
certs, res, outd, stf, jbf = sys.argv[1:6]; opt = dict(x.split('=', 1) for x in sys.argv[6:]); ns = opt.get('NS', 'C1'); cmax = float(opt.get('CMAX', 4)); want = set(open(opt['ONLY']).read().split()) if 'ONLY' in opt else None; PK = opt.get('PK', 'GP2NB')
DATA = {}
if 'DATA' in opt:
    for ln in open(opt['DATA']):
        q = ln.rstrip('\n').split('\t')
        if len(q) >= 5 and not ln.startswith('#'): DATA[q[0]] = q[1:5]
FILES = [f for x in res.split(',') for f in (sorted(glob.glob(x + '/*.tsv')) if os.path.isdir(x) else [x])]
def safe(nm):
    s = re.sub(r'[^A-Za-z0-9]', '_', nm)
    return s if s[:1].isalpha() else 'L' + s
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
def one(job):
    nm, s, n, (cls, pcl, hl, P, v1bad) = job; row_ = [nm, cls, '%.1f' % s[0] if s[0] < 1e17 else '-', '%.1f' % n[0] if n[0] < 1e17 else '-']
    op = ''.join(k for k, x in (('S', s), ('N', n)) if x[0] > 1e17)
    if op: return row_ + ['OPEN ' + op, '-', '-'], None
    mod = '%s.%s.%s' % (PK, ns, safe(nm)); X = 'HDP1.Ch.m1k0.ch' if cls == '1' else 'HDP1.Ch.m3k0.ch'; p = '.two' if cls == '1' else '.three'
    if DATA and nm not in DATA: return row_ + ['NODATA', '-', '-'], None
    DM, PCN, HN, CN = DATA[nm] if DATA else (None, 'pc0', 'hh0', 'p')
    cnt, o, price = collections.Counter(), [], 0
    try:
        K.ARI[:] = ['AZ', 'arZ']; K.V1BAD[0] = v1bad; ZZ = {sd: row(x).split() for sd, x in (('S', s), ('N', n))}; K.REL[0] = any('j' in z for z in ZZ.values()); G = ('U0AK.G6.tstM6', 'U0AK.G6.sideM6', 'KP (U0AK.G6.RM6 %s) (Fl × Nat)') if K.REL[0] else ('U0AK.G5.tstM5', 'U0AK.G5.sideM5', 'KP (U0AK.G5.RM5 %s PFl BRec3) (Fl × Nat)'); K.RU.certs.sw, K.RU.certs.set = 0, False; TT = {sd: K.tree(ZZ[sd], cnt) for sd, x in (('S', s), ('N', n))}
        for sd, x in (('S', s), ('N', n)):
            sg = 'true' if sd == 'S' else 'false'; sw, t = TT[sd]; price += t[-1]; w = 'true' if sw else 'false'
            F = '(rwK %s %s %s)' % (X, PCN, HN); T = G[0] + ' %s pt5 ptM (%s).mx1 %s %s %s' % (K.ARI[1], X, sg, PCN, HN); Zt = 'zvK (%s).mx1 %s %s %s' % (X, sg, PCN, HN)
            tx, pf = K.split(sw, t, sd, F, CN, T, Zt, o, cmax)
            o.append('noncomputable def t%s : %s := %s' % (sd, G[2] % K.ARI[0], tx))
            o.append('theorem b%s : ' % sd + G[1] + ' %s pt5 ptM %s %s %s %s %s %s t%s loA hiA = true :=\n  show kpB %s %s (%s) (%s) loA hiA t%s (idA %s) loA hiA = true from %s' % (K.ARI[1], X, sg, PCN, HN, CN, w, sd, F, CN, T, Zt, sd, w, pf))
    except (K.Bad, K.RU.Unread) as e: return row_ + ['UNREAD %s' % e, '-', '-'], None
    L = ['import GP2NB.FinerV2'] + (['import U0AK.LgtV6'] if K.REL[0] else []) + (['import %s' % DM] if DM else []) + (['import U0AK.SegQV1'] if K.ARI[0] != 'AZ' else []) + ['import F2NG.ObjZ1', '', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option exponentiation.threshold 5000', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '',
         '/-! # %s (gPathH2, input 3, hD; nbk/gen7/gen_fsG_v6.py over eatfLeaf1\'s gen_ktG_v6.py): the finer set `FPK.FS.FSet` of line %s (c143rc3L2) and its sign partners in `HDFIN.KW` on tilted boxes: %s; estimate %.0f s. Standard axioms only. -/' % (mod, nm, ' '.join('%s %d' % x for x in sorted(cnt.items())), price), '', 'namespace %s' % mod, '',
         'open C14HD (stI TD NT2 i3)\nopen VCHD (BRec3)\nopen U0AN U0AN.G F2NG HDP1 RTKC RTHD1 HDFIN FLW494 Q2AF E1L2KT', 'open RCLOC.EdgeW (MPos)', '',
         ] + ([] if DM else ['def pc0 : List ℤ := [%s]' % ', '.join(map(Z, pcl)), 'def hh0 : List ℤ := [%s]' % ', '.join(map(Z, hl)),
         'noncomputable def p : List KL2.CP := [%s]' % ',\n  '.join('⟨[%s], [%s], %d, %d⟩' % (', '.join(map(I, a)), ', '.join(map(I, b)), r, q) for a, b, r, q in P)]) + o
    L += ['theorem kl : RTKC.len6 %s = true := by decide +kernel' % CN,
          'theorem kw (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) : InKW %s (FPK.FS.FSet %s %s %s %s) :=' % (p, X, PCN, HN, CN),
          ('  GP2NB.inKW_fsetT (U0AK.G6.tstM6 %s pt5 ptM) hEq %s (U0AK.G6.tstM6_env %s pt5 ptM %s) kl bS bN' % (K.ARI[1], X, K.ARI[1], X) if K.REL[0] else '  GP2NB.inKW_fset5 %s pt5 ptM hEq %s kl bS bN' % (K.ARI[1], X)), '', 'end %s' % mod, '', '#print axioms %s.kw' % mod, '']
    f = os.path.join(outd, mod.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(f), exist_ok=True); tx = '\n'.join(L); open(f + '.part', 'w').write(tx); os.replace(f + '.part', f)
    return row_ + ['OK', mod + '.kw', mod], (mod, price, len(tx))
def main():
    R, bad = index(); names = sorted({a for a, _ in R}); D = {}
    for fn in certs.split(','):
        for ln in open(fn):
            nm = ln.split(' ', 1)[0]
            if nm not in D and ((nm, 'S') in R or (nm, 'N') in R):
                w = ln.split(); assert w[3] == '6' and len(w) == 450, (nm, len(w)); p = [int(x) for x in w[18:]]; assert len(p) == 432
                D[nm] = (w[2], [int(x) for x in w[6:9]], [int(x) for x in w[9:12]], [(p[72 * a:72 * a + 35], p[72 * a + 35:72 * a + 70], p[72 * a + 70], p[72 * a + 71]) for a in range(6)], int(w[8]) < int(w[11]))
    N = (1e18, 0, 0, 0); mx = float(opt.get('MAXP', 1e17)); J = [(nm, R.get((nm, 'S'), N), R.get((nm, 'N'), N), D[nm]) for nm in names if nm in D]; J = [j for j in J if max(j[1][0], j[2][0]) > 1e17 or j[1][0] + j[2][0] <= mx]
    if int(opt.get('LIMIT', 0)): J = [j for j in J if max(j[1][0], j[2][0]) < 1e17][:int(opt['LIMIT'])]
    J.sort(key=lambda j: -min(j[1][0] + j[2][0], 1e6)); st, jobs, tot = [], [], collections.Counter()
    with multiprocessing.get_context('fork').Pool(int(opt.get('NP', 8))) as P:
        for r, j in P.imap_unordered(one, J, chunksize=1):
            st.append(r); tot[' '.join(r[4].split()[:3])] += 1
            if j: jobs.append(j)
    assert len(st) == len(J), (len(st), len(J))
    open(stf, 'w').write(''.join('\t'.join(map(str, r)) + '\n' for r in sorted(st))); open(jbf, 'w').write(''.join('%s\t%.1f\t%d\n' % j for j in sorted(jobs, key=lambda x: -x[1])))
    print('files', len(FILES), 'cut lines', bad, 'lines', len(names), 'with numbers', len(D), 'looked at', len(J), dict(tot), 'modules', len(jobs), 'price h %.1f' % (sum(j[1] for j in jobs) / 3600), 'GB %.2f' % (sum(j[2] for j in jobs) / 1e9), 'largest %.0f' % max([j[1] for j in jobs] or [0]))
if __name__ == '__main__': main()
