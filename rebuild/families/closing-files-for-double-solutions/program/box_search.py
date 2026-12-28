#!/usr/bin/env python3
"""box_search.py TOP TABLE OUT KIT WORK LANES : the covering of the boxes of one closing file is searched anew and written as Lean texts.
TOP a closing file GKM.<group>.<P|J|R><number>; its theorems c<number> say: every root that a pair certificate describes, and its partner of the other sign, lies in the set HDFIN.KW p
TABLE the lines of its certificates (number TAB line for certmaker)
OUT the texts: OUT/GKM/<group>/<P3>.lean (the closing file: data of the certificates, theorems c<number>, the same statements as ours) and OUT/GKM/<group>_<P3>n/*.lean (the inner files; how many they are, and what they are called, hangs on the search)
KIT programs, compiled or not (see make.sh); WORK a folder that may be emptied afterwards"""
import sys, os, json, subprocess, gzip, re, time, shutil
from concurrent.futures import ThreadPoolExecutor
TOP, TAB, OUT, KIT, WK, LN = sys.argv[1:7]; LN = int(LN); t0 = time.time(); _, G, J = TOP.split('.'); g = G + '_' + J; ST = g + 'n'; KIT, WK, OUT = map(os.path.abspath, (KIT, WK, OUT)); os.makedirs(WK, exist_ok=True)
rows = [l.rstrip('\n').split('\t', 1) for l in open(TAB)]; num = [int(r[0]) for r in rows]; TH = float; ML = int(os.environ.get('LEVELS', '4'))
def maker(L):
    r = subprocess.run([KIT + '/certmaker', 'makeY', KIT + '/systems'], input='\n'.join(L) + '\n', capture_output=True, text=True); C = [json.loads(l) for l in r.stdout.splitlines()]
    if len(C) != len(L): print('A CERTIFICATE CANNOT BE MADE', TOP, r.stderr[-200:]); sys.exit(4)
    return C
def pack(P, C):
    os.makedirs(P, exist_ok=True); open('%s/%s.group.jsonl' % (P, g), 'w').write(json.dumps({'t': 'group', 'form': C[0]['form']}) + '\n' + ''.join(json.dumps(dict(t='cert', **{k: v for k, v in c.items() if k != 't'})) + '\n' for c in C)); open('%s/%s.forms' % (P, g), 'w').write(''.join(c['form'] + '\n' for c in C))
r16 = lambda x: (x + 32768) >> 16
def round64(c):          # a certificate at 2^-80 rounded to 2^-64, radii with room for it: what the search programs read; the kernel compares both. Room for the moved point: 64 * 2^-50 * sum |c| (check of GKN.E6), for half widths below 2^-14 64 * 2^-45 * sum |c| (check of GKN.E8)
    far = 39 if min(c['h']) >> 16 < 1 << 50 else 44
    sx = c['SX']; X = [[[r16(v << sx) for v in t] for t in x] for x in c['X']]; rad = [0] * 22
    for a in range(11):
        for t in range(2): rad[a + 11 * t] = -(-c['rad'][a + 11 * t] >> 16) + 64 + (sum(map(abs, X[a][t])) >> far) + 1
    d = dict(c, S=64, SX=0, pc=[r16(v) for v in c['pc']], h=[r16(v) for v in c['h']], rad=rad, X=X); d.pop('Y', None); return d
MON = {}
def mono(D):
    if D not in MON: MON[D] = [(d - a, a - b, b) for d in range(D + 1) for a in range(d + 1) for b in range(a + 1)]
    return MON[D]
def parts(c, k):         # the eight halves of the box, each with a start value: the centre polynomials at its middle
    o = []; mo = mono(c['cfg'][2])
    for i0 in (0, 1):
        for i1 in (0, 1):
            for i2 in (0, 1):
                pc, h, q = [], [], []
                for t, i in enumerate((i0, i1, i2)): lo = c['pc'][t] - c['h'][t]; a, b = c['h'][t] * i // 2, c['h'][t] * (i + 1) // 2; pc.append(lo + a + b); h.append(b - a); q.append((pc[-1] - c['pc'][t]) / c['h'][t])
                root = [round(sum(v * q[0] ** m[0] * q[1] ** m[1] * q[2] ** m[2] for v, m in zip(p, mo) if v)) for x in c['X'] for p in x]; o.append(('\t'.join([c['form'], ','.join(map(str, pc)), ','.join(map(str, h)), ','.join(map(str, c['cfg'])), '%d,%d,%d,%d' % (c['W'], c['S'], c['SX'], c.get('SY', 30)), ','.join(map(str, [c['S'] - c['SX']] + root)), '', '']), [k, i0, i1, i2]))
    return o
E = dict(os.environ, KIT=KIT + '/lkit', TILT=KIT + '/tilt', TENG='eng50mt', THREADS='1', OMP_NUM_THREADS='1', PAR='1', CHK='24', TPB='500', R5='99', PMAX='25', QMAX='25', QHI='400', BE='pp=2 pdep=16 pqf=0 pfix=8 bud=60 fea=60 pbud=3000', EB='0.8', TFROM='1', STAGES='OET')
def ladder(lv): return [('.01', '16', '3', '300', '120'), ('.003', '34', '4', '900', '300')] if lv == 0 and ML else [('.01', '16', '9', '3000', '1500'), ('.003', '34', '9', '9000', '1500'), ('.00035', '38', '9', '9000', '1500')] if lv >= ML else [('.003', '34', '1', '300', '60'), ('.00035', '38', '1', '300', '60')]
def search(a):
    P, k, lv, WD = a; say = []
    for th, md, nr, tl, tt in ladder(lv):
        o = '%s/s_%d_%s' % (WD, k, th); subprocess.run([sys.executable, KIT + '/light1_v11.py', P, g, str(k), o, th, md, nr], env=dict(E, TL=tl, TTO=tt), stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL); f = '%s/%s.%d.log' % (o, g, k); L = open(f).read().rstrip().split('\n')[-1] if os.path.exists(f) else 'no log'; say.append('%s/%s: %s' % (th, md, L[:120]))
        if ' whole ' in L: return o, say
    return None, say
D = WK + '/src'; os.makedirs(D, exist_ok=True)
def small80(t):          # half widths below 2^-14: the library file GKN.E8 (names ..81) in place of GKN.E6, and GKN.E9 where a box ends at tau = 1
    return re.sub(r'\bGKN\.(kill[TB]|head|cl\w+?)80(c?)\b', r'GKN.\g<1>81\g<2>', t.replace('import GKN.E6\n', 'import GKN.E8\nimport GKN.E9\n' if re.search(r'\bGKN\.cl\w+?80c\b', t) else 'import GKN.E8\n'))
def show(P, W, stem, R, lv, k80):          # the closed certificates of one level as Lean files: tubes, sides, trees, joins
    for x in 'TENQ': os.makedirs('%s/%s' % (W, x), exist_ok=True)
    T, N, Q = [], [], []
    for k, o in sorted(R.items()):
        b = '%s/%s.%d' % (o, g, k); T.append(gzip.open(b + '.T.gz', 'rt').read()); N += [(l[:-3] if l.endswith('\tN\n') else l.rstrip('\n')) + '\n' for l in gzip.open(b + '.rows.tsv.gz', 'rt')]
        if os.path.exists(b + '.tilt.tsv.gz'): Q.append(gzip.open(b + '.tilt.tsv.gz', 'rt', errors='replace').read())
    open('%s/T/%s.out' % (W, g), 'w').write(''.join(T)); open('%s/N/%s.tsv' % (W, g), 'w').write(''.join(N)); open('%s/Q/%s.tsv' % (W, g), 'w').write(''.join(Q)); open(W + '/ids', 'w').write(''.join('%d\n' % k for k in sorted(R)))
    # every side with a row of the first engine once more by the second one, whose margins are wider; the printer takes these rows first
    subprocess.run([sys.executable, KIT + '/lkit/py/t2sides_v2.py', '%s/T/%s.out' % (W, g), g, W + '/s.sides'], stdout=subprocess.DEVNULL); K = set((l.split('\t', 3)[0], l.split('\t', 3)[2]) for l in N); S = [l for l in open(W + '/s.sides') if (l.split(' ', 3)[0], l.split(' ', 3)[2]) in K]
    def own(i):
        f = '%s/o%d' % (W, i); open(f + '.s', 'w').writelines(S[i:i + 60])
        try: subprocess.run([KIT + '/sides2', KIT + '/lkit/all101.charts', f + '.s', f + '.r'] + 'tube=7 lean=1 dep=40 part=2 verb=2 uni=0 laf=0 eh=0 gv=3 imp=0 pp=2 pdep=12 pqf=0 pfix=8 bud=600 fea=600 pbud=3000'.split(), stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=600, env=E)
        except subprocess.TimeoutExpired: pass
        return open(f + '.r').read() if os.path.exists(f + '.r') else ''
    with ThreadPoolExecutor(LN) as ex: X = ''.join(ex.map(own, range(0, len(S), 60)))
    open('%s/E/%s.tsv' % (W, g), 'w').write(''.join(l + '\n' for l in X.split('\n') if len(l.split('\t')) > 12 and int(l.split('\t')[4]) > 0 and float(l.split('\t')[11]) <= 40))
    e = dict(E, TILTF='%s/Q/%s.tsv' % (W, g), ALLCH=KIT + '/lkit/all101.charts', ONE=os.environ.get('ONE', '400'))
    if k80: e['K80'] = k80
    r = subprocess.run([sys.executable, KIT + '/gen_n9.py', '%s/%s.group.jsonl' % (P, g), '%s/T/%s.out' % (W, g), '%s/E/%s.tsv' % (W, g), g, stem, D, os.environ.get('MODCAP', '200'), '2.5', W + '/ids', '%s/N/%s.tsv' % (W, g), '/dev/null'], capture_output=True, text=True, env=e); print(r.stdout.strip()[-400:], r.stderr.strip()[-400:], flush=True); ix = {}
    for l in open('%s/GKM/%s.idx' % (D, stem)): a = l.split('\t'); ix[int(a[1])] = a[0]
    if k80:
        H = [min(c['h']) >> 16 for c in map(json.loads, list(open('%s/%s.group.jsonl' % (k80, g)))[1:])]
        for f in os.listdir('%s/GKM/%s' % (D, stem)):
            p = '%s/GKM/%s/%s' % (D, stem, f); t = open(p).read(); K_ = [int(x) for x in re.findall(r'^theorem k(\d+) ', t, re.M)]
            if any(H[k] < 1 << 50 for k in K_) or re.search(r'\bGKN\.cl\w+?80c\b', t): open(p, 'w').write(small80(t))
    if sorted(ix) != sorted(R): print('NOT ALL PRINTED', TOP, 'level', lv, sorted(set(R) - set(ix))); sys.exit(6)
    return ix
def close(C, lv):        # all certificates of a level -> number: closing file
    P = '%s/p%d' % (WK, lv); k80 = None; pack(P, C); stem = ST + ('L%d' % lv if lv else '')
    if C[0]['S'] == 80: k80 = P; P = '%s/q%d' % (WK, lv); pack(P, [round64(c) for c in C])
    with ThreadPoolExecutor(LN) as ex: R = list(ex.map(search, [(P, k, lv, WK) if lv == 0 else (P, k, lv, '%s/l%d' % (WK, lv)) for k in range(len(C))]))
    for k, (o, say) in enumerate(R):
        if lv == 0 or not o: print('level', lv, 'certificate', num[k] if lv == 0 else C[k]['par'], '|', ' || '.join(say), flush=True)
    op = [k for k, r in enumerate(R) if not r[0]]; ix = {}
    if op:
        if lv >= ML: print('OPEN', TOP, 'level', lv, op); sys.exit(5)
        F = [x for k in op for x in parts(C[k], k)]; Cf = maker([x[0] for x in F]); [c.update(par=x[1]) for c, x in zip(Cf, F)]; sub = close(Cf, lv + 1); ki = '%s/kill%d.idx' % (WK, lv + 1); open(ki, 'w').write(''.join('%s\t%d\n' % (m, k) for k, m in sorted(sub.items())))
        r = subprocess.run([sys.executable, KIT + ('/gen_ref_k80.py' if k80 else '/gen_ref_v3.py'), k80 or P, '%s/p%d' % (WK, lv + 1), g, stem + 'q', D, ki], capture_output=True, text=True, env=E); print(r.stdout.strip()[-300:], r.stderr.strip()[-300:], flush=True)
        for l in open('%s/GKM/%sq.idx' % (D, stem)): a = l.split('\t'); ix[int(a[1])] = a[0]
    R = {k: r[0] for k, r in enumerate(R) if r[0]}
    if R: ix.update(show(P, '%s/w%d' % (WK, lv), stem, R, lv, k80))
    if len(ix) != len(C): print('NOT ALL PRINTED', TOP, 'level', lv); sys.exit(6)
    return ix
C = maker([r[1] for r in rows]); ix = close(C, 0)
# the closing file: the data of the certificates under their own numbers and the theorems, each one the theorem of an inner file
lit = lambda v: str(v) if v >= 0 else '(%d)' % v; ll = lambda c: '[' + ', '.join(map(lit, c)) + ']'; W3 = {4: (22, 36), 5: (41, 57), 6: (51, 71), 7: (78, 100), 8: (92, 118)}
def packN(D_, c, b): n = (D_ + 1) * (D_ + 2) * (D_ + 3) // 6; c = list(c) + [0] * (n - len(c)); o = 1 << (b - 1); return sum((x + o) << (b * i) for i, x in enumerate(c))
FN = {'GZ': ('FGZ', '.one'), 'MZ1': ('FMZ1', '.two'), 'MZ2': ('FMZ2', '.three'), 'MZ1S': ('FMZ1S', '.two'), 'MZ2S': ('FMZ2S', '.three'), 'HZ': ('FBZ0', '.one'), 'NZ1': ('FBZ1', '.two'), 'NZ2': ('FBZ2', '.three')}; s = []
for k, c in enumerate(C):
    n = 'c%d' % num[k]; gR, gM, cd, yd = c['cfg']; bx = max(abs(x) for z in c['X'] for p in z for x in p).bit_length() + 2; fn, kw = FN[c['form']]; pre = 'HD45.MixKit80.' if c['S'] == 80 else ''; st = 'HD45.%s.certSetF %sK%d %sK%d %sK%d %s_pc %s_h %s_rR %s_rI %s_X T Rg' % (fn, pre, gR, pre, gM, pre, cd, n, n, n, n, n)
    s.append('noncomputable def %s_pc : List Int := %s\nnoncomputable def %s_h : List Int := %s\nnoncomputable def %s_rR : List Nat := %s\nnoncomputable def %s_rI : List Nat := %s\n' % (n, ll(c['pc']), n, ll(c['h']), n, ll(c['rad'][:11]), n, ll(c['rad'][11:])) + 'noncomputable def %s_Xn : List (Nat × Nat) := [%s]\n' % (n, ',\n '.join('(%d, %d)' % (packN(cd, x[0], bx), packN(cd, x[1], bx)) for x in c['X'])) + 'noncomputable def %s_X : List MixTM5.CT := %s_Xn.map (ctN (pos %d %d %d %d) %d %d)\n' % (n, n, c['W'], cd, *W3[cd], bx, c['SX'])
        + 'theorem %s (T : C143L1.LBox) (Rg : ℝ → ℝ → ℝ → Prop) : %s ⊆ HDFIN.KW %s ∧ K03HG.Cover.negSet (%s) ⊆ HDFIN.KW %s :=\n  %s.c%d T Rg\n\n' % (n, st, kw, st, kw, ix[k], k))
top = ''.join('import %s\n' % m for m in sorted(set(ix.values()))) + '\nset_option autoImplicit false\nset_option linter.all false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n/-! %s: %d pair certificates; the covering of their boxes stands in the files %s.* (searched anew) -/\n\nnamespace %s\n\nopen HDP1.KL2 GKF MixTM5 MixTMKits5 FLW494 WDL1 C14HD U0AN.G CLEBN1.HD F2NG HA1.GK HA1.GK.TM2 GBQ1E1C GKN\n\n' % (TOP, len(C), 'GKM.' + ST, TOP) + ''.join(s) + 'end %s\n\n' % TOP + ''.join('#print axioms %s.c%d\n' % (TOP, i) for i in num)
os.makedirs('%s/GKM/%s' % (OUT, G), exist_ok=True); inner = [x for x in sorted(os.listdir(D + '/GKM')) if os.path.isdir('%s/GKM/%s' % (D, x))]; [shutil.copytree('%s/GKM/%s' % (D, x), '%s/GKM/%s' % (OUT, x), dirs_exist_ok=True) for x in inner]; open('%s/GKM/%s/%s.lean' % (OUT, G, J), 'w').write(top)
print('WHOLE', TOP, 'certificates', len(C), 'inner files', sum(len(os.listdir('%s/GKM/%s' % (D, x))) for x in inner), 'seconds %.0f' % (time.time() - t0))
