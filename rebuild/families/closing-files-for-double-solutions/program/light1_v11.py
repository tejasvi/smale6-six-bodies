#!/usr/bin/env python3
# light1_v11.py (v10, the tree of a search with too many tubes is written too) (v9 + TTO = seconds of the first tree, TMAXT = most tubes of a tree: more = the search ends as open at once, the certificate is to be split, split1_v1.py) (v8 + TFROM = first round with the tilted stage: narrow tubes first, the tilted search only for what stays open on the line mass 5 = 0) (v8 = v7 + stage E of every round, before the tilted one: the parts with pp=2 pqf=0 pfix=8, which close sides of an almost massless body 5 with one box [: 21 of 24 where nothing else closed 10]; its price is not printed by the program: EB = 1.2 s a box) (v7 = v6 + QHI: after both programs a side whose cheapest row costs at most QHI s is taken in the same round (cutting the tube of a light side does not make it cheaper); B1, B5 = settings of the parts; TENG = name of the tilted engine: eng50mt for GZ charts, ) (v6 = v5 + PAR = number of chunks of sides worked on side by side, each engine call in a folder of its own; CHK = sides a chunk) (v5 = v4 + QMAX=25 s: a tilted side dearer than that is not taken before round RQ=6, its box is cut instead; the dear row stays for the end) (v4 = v3 + the tilted search eng49mt as second stage of every round (TILT=folder with eng49mt, mt101.charts; TPB=pbud 4000): mass 5 through INFINITY; its rows go to <STEM>.<NUMBER>.tilt.tsv.gz; v3 = v2 + from round R5 on both orientations with parts of any depth: pp=5 pbud=60000 [measured : 37 of 48 stubborn sides instead of 7]; RESUME=folder with <STEM>.<NUMBER>.{T,rows.tsv}.gz of an earlier run: goes on from its last tree; THREADS for the engine) PACK STEM NUMBER OUTDIR [THR0 .01] [MAXD0 16] [ROUNDS 9] : ONE pair certificate with a light body, closed with the engine ez7 alone: tubes of gk_t2 at the limit THR0, both sides (own tube, then parts with own matrices);
# a box with an open side is cut once more, up to ROUNDS times. OUTDIR/<STEM>.<NUMBER>.{T,rows.tsv,log}: last tree (one T line), all closed rows (certificate, tube data or -, tag N), log. Programs: environment KIT = folder with cpp/gk_t2, py/{t2sides_v2,conv_p15}.py, bin/ez7, all101.charts
import sys, os, subprocess, time, shutil, gzip
P, g, num, O = sys.argv[1:5]; num = int(num); T0 = float(sys.argv[5]) if len(sys.argv) > 5 else .01; D0 = int(sys.argv[6]) if len(sys.argv) > 6 else 16; NR = int(sys.argv[7]) if len(sys.argv) > 7 else 9
K = os.environ['KIT']; t0 = time.time(); os.makedirs(O, exist_ok=True); W = '%s/w_%s_%d' % (O, g, num); shutil.rmtree(W, ignore_errors=True); os.makedirs(W); os.chdir(W); os.environ['OMP_NUM_THREADS'] = os.environ.get('THREADS', '1'); log = open('%s/%s.%d.log' % (O, g, num), 'w')
CV = os.environ.get('GKT', 'gk_t2'); TS = os.environ.get('T2S', 't2sides_v2.py'); CH = K + '/' + os.environ.get('CHARTS', 'all101.charts'); EZ = K + '/bin/' + os.environ.get('EZ', 'ez7')
def run(a, to): 
    try: return subprocess.run(a, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=to).returncode
    except subprocess.TimeoutExpired: return 124
A1 = 'lean=1 part=2 verb=2 laf=1 eh=1 gv=3 lig=1 tube=0 dep=30 uni=2 bud=40 fea=40'.split()
A2 = 'lean=1 part=2 verb=2 laf=1 eh=1 gv=3 lig=1 tube=7 yown=1 pp=3 sw=1 pdep=13 uni=1 imp=0'.split()
cl = {}; dear = {}; lim = 1e9; only = set(); T = None; pr = 0.; TL = float(os.environ.get('TL', '9000')); PM = float(os.environ.get('PMAX', '8')); late = False
from concurrent.futures import ThreadPoolExecutor
PAR = int(os.environ.get('PAR', '1')); CHK = int(os.environ.get('CHK', '24')); CN = [0]
def pmap(fn, S, n):
    L = [S[k:k + n] for k in range(0, len(S), n)]; o = []
    def one(c):
        if time.time() - t0 > TL: globals()['late'] = True; return []
        CN[0] += 1; d = 'c%d' % CN[0]; os.makedirs(d, exist_ok=True)
        try: return fn(c, d)
        finally: shutil.rmtree(d, ignore_errors=True)
    if PAR == 1: return [x for c in L for x in one(c)]
    with ThreadPoolExecutor(PAR) as p: return [x for r in p.map(one, L) for x in r]
def eng(S, a, b, tag, eb=0):
    """engine on side lines S -> closed rows"""
    global pr
    n = 0
    def fn(c, d):
        open(d + '/x.sides', 'w').write(''.join(c)); run([EZ, CH, d + '/x.sides', d + '/r.tsv'] + a + b, 5400)
        if not os.path.exists(d + '/r.tsv'): return []
        if tag: subprocess.run('python3 -I %s/py/conv_p15.py < %s/r.tsv > %s/c.tsv' % (K, d, d), shell=True); return open(d + '/c.tsv').readlines()
        return open(d + '/r.tsv').readlines()
    for l in pmap(fn, S, CHK):
        q = l.rstrip('\n').split('\t')
        if eb and len(q) > 11 and int(q[4]) > 0: q[11] = '%.2f' % (eb * int(q[4]))
        if len(q) > 11 and int(q[4]) > 0 and float(q[11]) > lim:
            if (q[0], q[2]) in dear and float(dear[q[0], q[2]].split('\t')[11]) <= float(q[11]): continue
            dear[q[0], q[2]] = '\t'.join(q + ([] if tag else ['-']) + ['N']); continue
        if len(q) > 11 and int(q[4]) > 0: cl[q[0], q[2]] = '\t'.join(q + ([] if tag else ['-']) + ['N']); pr += float(q[11]); n += 1
    return n
TI = os.environ.get('TILT'); TPB = os.environ.get('TPB', '4000'); QL = float(os.environ.get('QMAX', '25')); RQ = int(os.environ.get('RQ', '6')); TMAXT = int(os.environ.get('TMAXT', '0')); TTO = float(os.environ.get('TTO', '1500')); RN = 0; ti = {}; STG = os.environ.get('STAGES', 'OETP'); BE = os.environ.get('BE', 'pp=2 pdep=16 pqf=0 pfix=8 bud=300 fea=300 pbud=20000'); EB = float(os.environ.get('EB', '1.2'))
TO = 'lean=1 uk=0 uni=0 tube=7 sw=1 yown=1 part=2 dep=40 siz=0 hv=1 top=.97 aff=3 verb=2 rdep=50 hvy=0 ali=2 alm=3 hvp=1 efb=2 rd=1 cn=0 cc=0 lgt=1 rc=0 rn=1 mass=0 rk=1 mgw=1.5 mgf=1.25 mgn=1.1 dmg=1.15 cbr=1.15 tdep=30 kwn=1 rnm=2 asp=8 c3=2 crat=.3 ali=0'.split()
def tilt(S):
    """the engine on the side lines S -> rows in ti, a short row (tag Q, price 2 s a unit) in cl"""
    global pr
    n = 0
    def fn(c, d):
        open(d + '/t.sides', 'w').write(''.join(l.replace(' mix', ' mt_mix', 1) for l in c))
        try: subprocess.run([TI + '/' + os.environ.get('TENG', 'eng49mt'), TI + '/mt101.charts', d + '/t.sides', d + '/t.tsv'] + TO + ['pbud=' + TPB], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=3000, preexec_fn=lambda: __import__('resource').setrlimit(__import__('resource').RLIMIT_STACK, (-1, -1)), env=dict(os.environ, OMP_STACKSIZE='256M'))
        except subprocess.TimeoutExpired: pass
        return open(d + '/t.tsv', errors='replace').readlines() if os.path.exists(d + '/t.tsv') else []
    if True:
        for l in pmap(fn, S, 200 if PAR == 1 else CHK):
            q = l.rstrip('\n').split('\t')
            if len(q) > 16 and q[4] == 'closed':
                u = float(q[5].split()[1]); ti[q[0], q[2]] = l.rstrip('\n'); W_ = cl if 2 * u <= QL or RN >= RQ else dear
                if W_ is dear and (q[0], q[2]) in dear and float(dear[q[0], q[2]].split('\t')[11]) <= 2 * u: continue
                W_[q[0], q[2]] = '\t'.join([q[0], q[1][3:], q[2], q[3], '1', '0', '0', '-', '-', '-', '0', '%.2f' % (2 * u), '-', 'Q'])
                if W_ is cl: pr += 2 * u; n += 1
    return n
R5 = int(os.environ.get('R5', '2')); PM5 = float(os.environ.get('PMAX5', '45')); RES = os.environ.get('RESUME'); R0 = 0; key = lambda l: (l.split(' ', 3)[0], l.split(' ', 3)[2]); Tp = None
B1 = os.environ.get('B1', 'pp=3 pdep=13 bud=400 fea=300 pbud=8000'); B5 = os.environ.get('B5', 'pp=5 pdep=16 bud=100 fea=80 pbud=60000'); QHI = float(os.environ.get('QHI', '0')); B9 = 'pp=5 pdep=16 bud=400 fea=300 pbud=200000'; A2 = [x for x in A2 if not x.startswith(('pp=', 'pdep='))]
if RES and os.path.exists('%s/%s.%d.T.gz' % (RES, g, num)):
    Tp = gzip.open('%s/%s.%d.T.gz' % (RES, g, num), 'rt').read(); R0 = int(os.environ.get('RROUND', '10'))
    for l in gzip.open('%s/%s.%d.rows.tsv.gz' % (RES, g, num), 'rt'):
        q = l.rstrip('\n').split('\t'); cl[q[0], q[2]] = l.rstrip('\n'); pr += float(q[11])
    rc = run([K + '/cpp/' + CV, '%s/%s.group.jsonl' % (P, g), '%s/%s.forms' % (P, g), 'a.out', str(num), str(num + 1), str(T0), str(D0)], 1500); run(['python3', '%s/py/%s' % (K, TS), 'a.out', g, 's.sides'], 600); base = set(l.split(' ', 1)[0].split(':')[3] for l in open('s.sides'))
    open('a.out', 'w').write(Tp); run(['python3', '%s/py/%s' % (K, TS), 'a.out', g, 's.sides'], 600)
    for l in open('s.sides'):   # every box between a leaf of the first tree and a leaf of the last one may be cut
        p = l.split(' ', 1)[0].split(':')[3]
        if p in base: continue
        for k in range(len(p) - 2, -1, -2):
            only.add(p[:k])
            if p[:k] in base: break
    print('resume: leaves', len(base), 'cut boxes', len(only), 'closed sides', len(cl), 'time s %.0f' % (time.time() - t0), file=log, flush=True)
for r in range(R0, R0 + NR + 1):
    RN = r
    if Tp and r == R0: open('a.out', 'w').write(Tp); rc = 0
    elif r == 0: rc = run([K + '/cpp/' + CV, '%s/%s.group.jsonl' % (P, g), '%s/%s.forms' % (P, g), 'a.out', str(num), str(num + 1), str(T0), str(D0)], TTO)
    else: open('only.txt', 'w').write('%d\t%s\n' % (num, ' '.join(sorted(only)))); rc = run([K + '/cpp/' + CV, '%s/%s.group.jsonl' % (P, g), '%s/%s.forms' % (P, g), 'a.out', str(num), str(num + 1), str(T0), str(D0 + r), '0', 'only.txt'], 1500)
    L = [l for l in open('a.out') if l.startswith('T %d ' % num)] if os.path.exists('a.out') else []
    if not L: print('no tree, round', r, 'rc', rc, file=log); break
    T = L[0]; run(['python3', '%s/py/%s' % (K, TS), 'a.out', g, 's.sides'], 600); S = [l for l in open('s.sides')]; new = [l for l in S if (l.split(' ', 3)[0], l.split(' ', 3)[2]) not in cl]; n0 = len(new)
    if TMAXT and len(S) // 2 > TMAXT: print('END', g, num, 'open %d' % len(new), 'tubes', len(S) // 2, 'too many tubes, time s %.0f' % (time.time() - t0), file=log); gzip.open('%s/%s.%d.T.gz' % (O, g, num), 'wt', 5).write(T); T = None; break
    o1 = eng(new, A1, [], False) if 'O' in STG else 0; new = [l for l in new if (l.split(' ', 3)[0], l.split(' ', 3)[2]) not in cl]
    lim = PM; oe = eng(new, A2, BE.split(), True, EB) if 'E' in STG and new else 0; lim = 1e9; new = [l for l in new if (l.split(' ', 3)[0], l.split(' ', 3)[2]) not in cl]
    ot = tilt(new) if TI and 'T' in STG and r - R0 >= int(os.environ.get('TFROM', '0')) else 0; new = [l for l in new if (l.split(' ', 3)[0], l.split(' ', 3)[2]) not in cl]
    last = r >= R0 + NR - 1; lim = 1e9 if r >= 5 else PM5 if r >= R5 else PM; o2 = 0 if 'P' not in STG or not new else eng(new, A2, (B9 if last else B5 if r >= R5 else B1).split(), True); new = [l for l in new if (l.split(' ', 3)[0], l.split(' ', 3)[2]) not in cl]
    if QHI and new:
        for k in [(l.split(' ', 3)[0], l.split(' ', 3)[2]) for l in new]:
            if k in dear and float(dear[k].split('\t')[11]) <= QHI: cl[k] = dear[k]; pr += float(dear[k].split('\t')[11])
        new = [l for l in new if (l.split(' ', 3)[0], l.split(' ', 3)[2]) not in cl]
    lim = 1e9
    if (last or late) and new:   # nothing cheaper came: the dear rows of these very boxes
        for k in [(l.split(' ', 3)[0], l.split(' ', 3)[2]) for l in new]:
            if k in dear: cl[k] = dear[k]
        new = [l for l in new if (l.split(' ', 3)[0], l.split(' ', 3)[2]) not in cl]
    print('round', r, 'tubes', len(S) // 2, 'new sides', n0, 'own', o1, 'one', oe, 'tilt', ot, 'parts', o2, 'open', len(new), 'price s %.0f' % pr, 'time s %.0f' % (time.time() - t0), file=log, flush=True)
    if not new or late: break
    only |= set(l.split(' ', 1)[0].split(':')[3] for l in new)
if T:
    gzip.open('%s/%s.%d.T.gz' % (O, g, num), 'wt', 5).write(T); names = set((l.split(' ', 3)[0], l.split(' ', 3)[2]) for l in S); u = [cl[k] for k in cl if k in names]; gzip.open('%s/%s.%d.rows.tsv.gz' % (O, g, num), 'wt', 5).write(''.join(x + '\n' for x in u if not x.endswith('\tQ')))
    if any(x.endswith('\tQ') for x in u): gzip.open('%s/%s.%d.tilt.tsv.gz' % (O, g, num), 'wt', 5).write(''.join(ti[k] + '\n' for k in ti if k in names and cl[k].endswith('\tQ')))
    print('END', g, num, 'whole' if not new else 'open %d' % len(new), 'tubes', len(S) // 2, 'price s %.0f' % sum(float(x.split('\t')[11]) for x in u), 'time s %.0f' % (time.time() - t0), file=log)
os.chdir(O); shutil.rmtree(W, ignore_errors=True)
