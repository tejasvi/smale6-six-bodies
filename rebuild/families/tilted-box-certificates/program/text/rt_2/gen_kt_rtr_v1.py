#!/usr/bin/env python3
"""gen_kt_rtr_v1.py = the gen_kt_v4.py (56d8d8df18d15ad0) with MAP=<table in the form of SSMAP> (kits of every certificate; the second set MixTMKitsW192 too) and PK=<package> (line 494: RTKC.KT.<stem>.M<k>c<i>.kw)
gen_kt_v4.py CERTS RESULTS OUTSRC STATUS JOBS [NS=T1] [CMAX=4] [ONLY=file] [LIMIT=n] [NP=8] [MAXP=price] (input 3, hD): Lean modules E1L2KC.<NS>.<stem>.M<k>c<i> with the theorem kw : InKW p (FLW494.certSetS X K12 K6 K10 ..) (E1L2KT.CertP.inKW_certP) for certificates with both sides closed by the tilted search.
CERTS: input lines of the engine (comma list; name side class nu m leaf | pc 3 | h 3 | box 6 | per unknown re 35 im 35 rr ri, whole numbers at 2^-64); RESULTS: engine rows with text (aff=3): files, folders (all *.tsv in them) or a comma list; the cheapest closed row of a side counts; rows are read by place, so the memory stays small.
STATUS: certificate, class, price S, price N, state, theorem, module; JOBS: module, price, bytes"""
import os, sys, collections, glob, multiprocessing
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kt_lib as K
def I(n): return '(.ofNat %d)' % n if n >= 0 else '(.negSucc %d)' % (-n - 1)
certs, res, outd, stf, jbf = sys.argv[1:6]; opt = dict(x.split('=', 1) for x in sys.argv[6:]); ns = opt.get('NS', 'T1'); cmax = float(opt.get('CMAX', 4)); want = set(open(opt['ONLY']).read().split()) if 'ONLY' in opt else None; PK = opt.get('PK', 'E1L2KC'); KT = {}
if 'MAP' in opt:
    for l in open(opt['MAP']):
        f = l.rstrip('\n').split('\t')
        if f[2] == 'certSetS': KT.setdefault(f[7] + '.' + f[8], set()).add((f[4], f[5], f[6]))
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
def one(job):
    nm, s, n, (cls, P) = job; row_ = [nm, cls, '%.1f' % s[0] if s[0] < 1e17 else '-', '%.1f' % n[0] if n[0] < 1e17 else '-']
    op = ''.join(k for k, x in (('S', s), ('N', n)) if x[0] > 1e17)
    if op: return row_ + ['OPEN ' + op, '-', '-'], None
    ks, i = nm.rsplit('.', 1); _, stem, mk = ks.split('.'); mod = '%s.%s.%s.%sc%s' % (PK, ns, stem, mk, i); c = 'FLW494.%s.c%s' % (ks, i); X = 'HDP1.Ch.m1k0.ch' if cls == '1' else 'HDP1.Ch.m3k0.ch'; p = '.two' if cls == '1' else '.three'
    cnt, o, price = collections.Counter(), [], 0
    kk = KT.get(nm, {('K12', 'K6', 'K10')} if not KT else ())
    if len(kk) != 1: return row_ + ['UNREAD kits', '-', '-'], None
    kr, km, kc = next(iter(kk))
    try:
        for sd, x in (('S', s), ('N', n)):
            sg = 'true' if sd == 'S' else 'false'; sw, t = K.tree(row(x).split(), cnt); price += t[-1]; w = 'true' if sw else 'false'
            F = '(rwK %s %s_pc %s_h)' % (X, c, c); T = 'tstS arZ pt5 ptM (%s).mx1 %s %s_pc %s_h' % (X, sg, c, c); Z = 'zvK (%s).mx1 %s %s_pc %s_h' % (X, sg, c, c)
            tx, pf = K.split(sw, t, sd, F, 'p', T, Z, o, cmax)
            o.append('noncomputable def t%s : KP (E1L2KT.RS AZ PFl BRec3) (Fl × Nat) := %s' % (sd, tx))
            o.append('theorem b%s : sideP arZ pt5 ptM %s %s %s_pc %s_h p %s t%s loA hiA = true :=\n  show kpB %s p (%s) (%s) loA hiA t%s (idA %s) loA hiA = true from %s' % (sd, X, sg, c, c, w, sd, F, T, Z, sd, w, pf))
    except (K.Bad, K.RU.Unread) as e: return row_ + ['UNREAD %s' % e, '-', '-'], None
    L = ['import E1L2KT.CertP', 'import F2NG.ObjZ1', 'import FLW494.%s' % ks, '', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option exponentiation.threshold 5000', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '',
         '/-! # %s (e1Lead2, input 3, hD; kt/gen/gen_kt_v4.py): blocks of certificate %s and their sign partners in `HDFIN.KW` on tilted boxes: %s; estimate %.0f s. Standard axioms only. -/' % (mod, nm, ' '.join('%s %d' % x for x in sorted(cnt.items())), price), '', 'namespace %s' % mod, '',
         'open C14HD (stI TD NT2 i3)\nopen VCHD (BRec3)\nopen U0AN U0AN.G F2NG HDP1 RTKC RTHD1 HDFIN MixTMKits5 FLW494 Q2AF E1L2KT', 'open RCLOC.EdgeW (MPos)', '',
         'noncomputable def p : List KL2.CP := [%s]' % ',\n  '.join('⟨[%s], [%s], %d, %d⟩' % (', '.join(map(I, a)), ', '.join(map(I, b)), r, q) for a, b, r, q in P)] + o
    L += ['theorem a : polK %s %s %s %s_pc %s_h %s_rR %s_rI %s_X p = true := by decide +kernel' % (kr, km, kc, c, c, c, c, c),
          'theorem kw (hEq : GBRest.EdgeClosed GBRest.EqCubesReg) (T : C143L1.LBox) (Rg : ℝ → ℝ → ℝ → Prop) : InKW %s (FLW494.certSetS %s %s %s %s %s_pc %s_h %s_rR %s_rI %s_X T Rg) :=' % (p, X, kr, km, kc, c, c, c, c, c),
          '  inKW_certP arZ pt5 ptM hEq %s %s %s %s %s_lok (by decide) rfl rfl a bS bN T Rg' % (X, kr, km, kc, km), '', 'end %s' % mod, '', '#print axioms %s.kw' % mod, '']
    f = os.path.join(outd, mod.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(f), exist_ok=True); tx = '\n'.join(L); open(f + '.part', 'w').write(tx); os.replace(f + '.part', f)
    return row_ + ['OK', mod + '.kw', mod], (mod, price, len(tx))
def main():
    R, bad = index(); names = sorted({a for a, _ in R}); D = {}
    for fn in certs.split(','):
        for ln in open(fn):
            nm = ln.split(' ', 1)[0]
            if nm not in D and (nm, 'S') in R or (nm, 'N') in R and nm not in D:
                w = ln.split(); assert w[3] == '6'; p = [int(x) for x in w[18:]]; assert len(p) == 432
                D[nm] = (w[2], [(p[72 * a:72 * a + 35], p[72 * a + 35:72 * a + 70], p[72 * a + 70], p[72 * a + 71]) for a in range(6)])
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
