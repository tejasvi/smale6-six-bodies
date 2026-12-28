"""write.py MODULE OUT: writes the two texts R3KS/<set>/K<number>.lean and R3LS/<set>/F<number>.lean of the pair to which MODULE belongs, below the folder OUT.

Input are the stored records of data/: one line for each row, [row, module of the solution, name of the row there, kind, sign, direction, cell, branch, [degrees, centre, half widths, start point, start matrix, radii of the real parts, radii of the imaginary parts]], all numbers whole.  For every record the solution is computed once more by Newton steps in whole numbers (mixcore_twin_v4.newton) and the tree of boxes is searched (winh.run1).  No random choice, no floating point number goes into a text: the same bytes on every machine."""
import sys, os, json, re, subprocess
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); sys.path.insert(0, HERE); sys.dont_write_bytecode = True; sys.setrecursionlimit(10000)
os.environ['WINDOWS'] = DATA + '/windows.tsv'
import mixtm4_twin_v1 as T, mixcore_twin_v4 as CC
try:
    import twin_fast_v2 as TF; TF.install(T)          # needs python-flint: the same numbers, faster
except ModuleNotFoundError: pass
import ball as B, winh as WH, rows as RW
KITS = [T.mk_kit(g, 64, 192) for g in range(10)]; MAXBOXES = 40; WD = 72
TS6 = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)] + [(a, b, q - a - b) for q in range(2, 7) for a in range(q, -1, -1) for b in range(q - a, -1, -1)]; IX = set(TS6)
SFX = {('A', 1): 'A', ('B', 1): 'B', ('C', 1): 'Cp', ('C', -1): 'Cm', ('D2', 1): 'D2p', ('D2', -1): 'D2m', ('D1', 1): 'D1p', ('D1', -1): 'D1m'}

def kind_name(k, s): return '.' + k if k in 'AB' else '.%s %s' % (k, 'true' if s > 0 else 'false')
def pack(d):
    x = 0; assert all(m in IX for m in d)
    for i, m in enumerate(TS6):
        v = d.get(m, 0); assert 2 * abs(v) + 1 < 1 << WD; x |= (2 * abs(v) + (v < 0)) << (WD * i)
    return x
def signed(v): return '⟨%s, %d⟩' % ('true' if v < 0 else 'false', abs(v))
def rule(x): return '(.M %s %s)' % (signed(x[1][0] << 54), signed(x[1][1] << 54)) if x[0] == 'M' else '(.S %d %d %d %d)' % tuple(x[1:])
def opt(x): return 'none' if not x else '(some %s)' % rule(x)
def tree(t): return '(.wl %d)' % t[1] if t[0] == 'wl' else '(.lf %s %s)' % (opt(t[1]), opt(t[2])) if t[0] == 'ho' else '(.nd %d %s %s)' % (t[1], tree(t[2]), tree(t[3]))
def ints(l): return '[' + ', '.join('(%d)' % int(v) if int(v) < 0 else str(int(v)) for v in l) + ']'

OPTIONS = 'set_option autoImplicit false\nset_option linter.all false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n'
def pair(SET, NO, lines):
    """the two texts, and the rows whose tree has no piece outside the window"""
    KM = 'R3KS.%s.K%04d' % (SET, NO); FM = 'R3LS.%s.F%04d' % (SET, NO); a = []; b = []; tub = set(); rows = []; nowindow = set()
    for l in lines:
        i, mod, pre, kd, sg, D0, cell, branch, (cfg, pc, h, x0, Y0, rR, rI) = json.loads(l); u = '%s.%s' % (mod, pre)
        D = [int(v) for v in D0]; assert D[-1] == 6; D = D[:9] if len(D) == 10 else [D[0], D[1], -D[1], D[0], D[2], D[3], 0, 0, 0]
        prog, ou = RW.rows_tn(kd, sg, *D[:2], *D[4:6]) if len(D0) == 5 else RW.rows_bn(kd, sg, *D); cd, yd = cfg[:2]
        X, _ = CC.newton(KITS, 3, 8, cd, yd, pc, h, [tuple(v) for v in x0], [[tuple(y) for y in w] for w in Y0], prog, ou); P = []
        for v in X: re_, im_ = (T.digits(KITS[6], c) for c in v); P.append(({tuple(map(int, m)): int(c) for m, c in re_.items() if int(c)}, {tuple(map(int, m)): int(c) for m, c in im_.items() if int(c)}))
        rad = [max(p) for p in zip(rR, rI)]
        R = B.Rec(dict(kind=kd, sign=sg, pc=pc, h=h, X_full=[dict(re=[[list(m), c] for m, c in p[0].items()], im=[[list(m), c] for m, c in p[1].items()], rad=rad[j]) for j, p in enumerate(P)])); R.dir = D
        w = WH.WT['%s_%s' % (cell, branch)]; n, ok, out, ho, root = WH.run1(R, w, MAXBOXES); assert not ho, 'the row %d stays open' % i
        if out == 0: nowindow.add(i)
        cen = '[' + ', '.join('(%d, %d)' % (pack(p[0]), pack(p[1])) for p in P) + ']'; k = kind_name(kd, sg); sf = SFX[(kd, sg)]; tub.add(mod); rows.append(i)
        a.append('def r%d : Rc := ⟨%s, %s, %s, %s, %s, %d, %s⟩\ndef d%d : P55S.Bd := ⟨%s⟩\ndef w%d : Win := ⟨%d, %d, %d, %d⟩\ndef t%d : TrW := %s\ntheorem c%d : R3SL.chkWB d%d w%d r%d t%d bo1 = true := by decide +kernel\ntheorem h%d : holesW t%d bo1 = [] := by decide +kernel\n' % ((i, k, ints(pc), ints(h), ints(rad), ints(rad), WD, cen, i, ', '.join(map(str, D)), i) + tuple(w) + (i, tree(root), i, i, i, i, i, i, i)))
        b.append('noncomputable def r%d_S : RecD := ⟨%s.r%d.pc, %s.r%d.h, %s, %s, %d, %s.r%d.cen⟩\ntheorem r%d_rec : recOK K9 K6 ts6 %s_nw.1 r%d_S = true := by decide +kernel\ntheorem r%d_killBdKW : R3SL.TubeKillBdKW %s.w%d K9 K6 (%s) prog%s out%s %s.d%d %s_pc %s_h %s_rR %s_rI %s_nw.1 :=\n  R3SL.tubeKillBdKW_of (T := r%d_S) r%d_rec rfl (by decide +kernel) %s.c%d %s.h%d\n' % (i, KM, i, KM, i, ints(rR), ints(rI), WD, KM, i, i, u, i, i, KM, i, k, sf, sf, KM, i, u, u, u, u, u, i, i, KM, i, KM, i))
    K = 'import R3SL.TreeB1\n\n' + OPTIONS + "/-! written by r3a3Lean2's sltask_v2.py: input 3, core, curve I, slanted and bent boxes, set %s: records that die by the masses, by sizes or outside the windows of the cell (ekChart1's rules, check R3SL.chkWB) -/\n\nnamespace %s\n\nopen EKPS EBLeaf.Fine\n\n" % (SET, KM) + '\n'.join(a) + '\nend %s\n\n' % KM + ''.join('#print axioms %s.c%d\n' % (KM, i) for i in rows)
    F = 'import P55E.ProgsV2\nimport R3SL.LinkB1\nimport %s\n' % KM + ''.join('import %s\n' % m for m in sorted(tub)) + '\n' + OPTIONS + "/-! written by r3a3Lean2's sltask_v2.py: input 3, core, curve I, set %s: big slanted or bent tubes of t11b2b are dead for masses in the windows of the cell (meaning: R3SL.tubeKillBdKW_of) -/\n\nnamespace %s\n\nnoncomputable section\n\nopen MixTM5 MixTMC6 MixTMS MixTMKitsW192 P55E P55S Q12R\n\n" % (SET, FM) + '\n'.join(b) + '\nend\n\nend %s\n\n' % FM + ''.join('#print axioms %s.r%d_killBdKW\n' % (FM, i) for i in rows)
    return K, F, nowindow

LINK = re.compile(r"theorem r(\d+)_killBdKW : R3SL\.TubeKillBdKW (\S+) (K9 K6 .*?) :=\n  R3SL\.tubeKillBdKW_of (\(T := r\d+_S\) r\d+_rec rfl \(by decide \+kernel\) \S+ \S+)\n")
def second_form(text, nw):
    """rows without a piece outside the window get the theorem without a window first, and the one with it from there"""
    def f(m):
        i = int(m.group(1))
        if i not in nw: return m.group(0)
        return 'theorem r%d_killBdK : R3SL.TubeKillBdK %s :=\n  R3SL.tubeKillBdK_of %s (by decide +kernel)\ntheorem r%d_killBdKW : R3SL.TubeKillBdKW %s %s :=\n  R3SL.tubeKillBdKW_of_K r%d_killBdK\n' % (i, m.group(3), m.group(4), i, m.group(2), m.group(3), i)
    t, n = LINK.subn(f, text); assert n == text.count('_killBdKW : R3SL.TubeKillBdKW') > 0
    return re.sub(r'(#print axioms \S+\.r)(\d+)_killBdKW', lambda m: m.group(1) + m.group(2) + ('_killBdK' if int(m.group(2)) in nw else '_killBdKW'), t.replace('import R3SL.LinkB1\n', 'import R3SL.LinkB2\n'))

def put(out, module, text):
    p = os.path.join(out, *module.split('.')) + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True); open(p, 'w', encoding='utf-8').write(text)
def main(module, out):
    m = re.fullmatch(r'(R3KS|R3LS)\.(LWB\d+)\.([KF])(\d+)', module)
    if not m or (m.group(1) == 'R3KS') != (m.group(3) == 'K'):          # one pair of an older edition lies in data/ as it is
        q = DATA + '/plain/' + module.replace('.', '/') + '.lean'; assert os.path.isfile(q), 'not a module of this folder: ' + module; return put(out, module, open(q, encoding='utf-8').read())
    SET, NO = m.group(2), int(m.group(4)); key = '%s\t%d\t' % (SET, NO); line = next((l for l in open(DATA + '/index.tsv') if l.startswith(key)), None); assert line, 'not a module of this folder: ' + module
    _, _, part, at, size, form, n = line.rstrip('\n').split('\t'); f = open('%s/records/%s' % (DATA, part), 'rb'); f.seek(int(at)); z = f.read(int(size))
    lines = subprocess.run(['zstd', '-dcq'], input=z, stdout=subprocess.PIPE, check=True).stdout.decode().splitlines(); assert len(lines) == int(n)
    K, F, nw = pair(SET, NO, lines); put(out, 'R3KS.%s.K%04d' % (SET, NO), K); put(out, 'R3LS.%s.F%04d' % (SET, NO), second_form(F, nw) if form == 'second' else F)
if __name__ == '__main__': main(sys.argv[1], sys.argv[2])
