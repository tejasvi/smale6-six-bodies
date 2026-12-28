#!/usr/bin/env python3
# gen_n9.py = gen_n8.py + pieces of the tree in modules of their own (T<k>, at most MODCAP s, independent: own copies of the data) when the tree of a certificate costs more than CAPT (300) s; the join only puts them together. gen_n8.py = gen_n7.py + sides closed by the tilted search (environment TILTF = rows of eng49mt; GKN.Q1 qS / qN over Q2AF.TiltZV1; text by af_hfz.py of the kit relk_v1; QC = units of one kernel check, 1 unit = 2.4 s). gen_n7.py = gen_n6.py + the tree of killT / killB in pieces of at most NB boxes (GKN.L7: polOK, tT1 .. tB3, killT_mk, killB_mk), so NO kernel check is long and the own memory stays near 1 GiB; certificates of at most ONE seconds stand whole in one module GKM.<STEM>.P<j> (one stage), dearer ones in S<j> + J<j>. Environment: SCALED=1: second family on the scaled charts (trees of gk_t6, GKN.S1 S3, C10DBL.S0 .. S2); K80 = folder of the pack at scale 2^80 (block 316_2_3: GROUP is then the rounded pack of rd80_v1.py, theorems of GKN.E6, kits HD45.MixKit80); ONE (80), NB (16); a box of the tree costs about .6 s in the kernel (degree 3), .48 s (degree 2)
# gen_n6.py GROUP.group.jsonl T_FILE ENGINE.tsv PACK STEM SRCROOT MODCAP LIM IDS.txt|- [NROWS.tsv|-] [RANK.txt] : pair certificates with LONG SIDES, in two stages:
# GKM.<STEM>.S<j> (stage 1, independent of each other): tubes D<i>_<k>, l<i>_<k> (leaf of the node), sides s<i>_<k>, n<i>_<k>; a side above LIM seconds is put together from small kernel checks (the HF1S.SplitV2: cutP prtP ownP cutF tubF cutW), so the memory stays that of one piece;
# GKM.<STEM>.J<j> (stage 2, imports its S modules): k<i> (GKN.killT / killB) and c<i>, the same statement as in gen_n2 .. gen_n5.
# NROWS: closed rows of the engine ez7 (certificate = last column, rule for a body 5 whose mass goes through zero; end test HF1S.tXZ, GKN.xS / xN). Tree readers: the ruls_w6, the ruls_c6; build / Side after the gen_hf_v5.
import sys, json, re, os, hashlib, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.setrecursionlimit(50000)
import ruls_w6 as U6
import ruls_c6 as UC
G, TF, EF, PK, ST, SR = sys.argv[1:7]; MC, LIM = float(sys.argv[7]), float(sys.argv[8]); IDS = None if sys.argv[9] == '-' else set(int(l.split()[0]) for l in open(sys.argv[9]) if l.strip()); NF = sys.argv[10] if len(sys.argv) > 10 else '-'
RK = dict((int(a), int(b)) for a, b in (l.split() for l in open(sys.argv[11]))) if len(sys.argv) > 11 else {}; ZC = set(); ONE80 = 2 ** 80; ONE = float(os.environ.get('ONE', '80')); NB = int(os.environ.get('NB', '16')); K80 = os.environ.get('K80'); OC = {}
if K80:
    q = -1
    for l in open('%s/%s' % (K80, os.path.basename(G))):
        if '"cert"' in l[:20]: q += 1; OC[q] = json.loads(l)
WEIGHTS = {0: (2, 3), 1: (3, 5), 2: (9, 13), 3: (19, 25), 4: (22, 36), 5: (41, 57), 6: (51, 71), 7: (78, 100), 8: (92, 118), 9: (114, 162), 10: (166, 196), 11: (221, 255), 12: (221, 261)}
nm3 = lambda D: (D + 1) * (D + 2) * (D + 3) // 6
lit = lambda v: str(v) if v >= 0 else '(%d)' % v
ll = lambda c: '[' + ', '.join(map(lit, c)) + ']'
def packN(D, c, b):
    n = nm3(D); c = list(c) + [0] * (n - len(c)); o = 1 << (b - 1); return sum((x + o) << (b * i) for i, x in enumerate(c))
width = lambda cs: max(abs(x) for c in cs for x in c).bit_length() + 2
def cps(p):
    out = []
    for q in p.rstrip(';').split(';'):
        m = re.match(r'\s*\[(.*?)\] \[(.*?)\] (\d+) (\d+)$', q.rstrip()); fx = lambda s: '[' + ', '.join(lit(int(x)) for x in s.split(',')) + ']'; out.append('⟨%s, %s, %s, %s⟩' % (fx(m.group(1)), fx(m.group(2)), m.group(3), m.group(4)))
    assert len(out) == 11; return '[' + ', '.join(out) + ']'
WR = {'S': '(.inl (.inl (.inl %s)))', 'U': '(.inl (.inr %s))', 'E': '(.inl (.inl (.inr (.inl %s))))', 'F': '(.inl (.inl (.inr (.inr %s))))', 'H': '(.inr %s)'}
WRN = dict({k: '(.inl %s)' % v for k, v in WR.items()}, D='(.inr (.inl %s))', D1='(.inr (.inr (.inl %s)))', D2='(.inr (.inr (.inr %s)))')
FO = {'GZ': ('C0', 'mix2_face_GZ_k3_S', '.one', 'cl0', 'false'), 'MZ1': ('C1', 'mix1_face_MZ_k3_S_conj', '.two', 'cl1', 'false'), 'MZ2': ('C2', 'mix3_face_MZ_k3_S_conj', '.three', 'cl2', 'false'), 'MZ1S': ('C1', 'mix1_face_MZ_k3_S_conj', '.two', 'cl1S', 'true'), 'MZ2S': ('C2', 'mix3_face_MZ_k3_S_conj', '.three', 'cl2S', 'true'),
      'HZ': ('C0', 'mix2_face_GZ_k3_S', '.one', 'clH0', None), 'NZ1': ('C1', 'mix1_face_MZ_k3_S_conj', '.two', 'clN1', None), 'NZ2': ('C2', 'mix3_face_MZ_k3_S_conj', '.three', 'clN2', None)}
SCA = os.environ.get('SCALED') == '1'
if SCA: FO.update(HZ=('CS0', 'C10DBL.S0', '.one', 'clH0s', None), NZ1=('CS1', 'C10DBL.S1', '.two', 'clN1s', None), NZ2=('CS2', 'C10DBL.S2', '.three', 'clN2s', None))
FN = {'GZ': 'FGZ', 'MZ1': 'FMZ1', 'MZ2': 'FMZ2', 'MZ1S': 'FMZ1S', 'MZ2S': 'FMZ2S', 'HZ': 'FBZ0', 'NZ1': 'FBZ1', 'NZ2': 'FBZ2'}
E = {}
for l in open(EF):
    a = l.rstrip('\n').split('\t'); p = a[0].split(':')
    if p[0].split('/')[-1] == PK and int(a[4]) > 0: E[p[1], p[3], p[4], a[2]] = (a[-2].strip(), a[-1], float(a[11]), '')
if NF != '-':   # my own engine's row goes first: the kernel refuses ez7's plain mass test on side S 
    for l in open(NF):
        a = l.rstrip('\n').split('\t'); p = a[0].split(':'); k = (p[1], p[3], p[4], a[2])
        if p[0].split('/')[-1] == PK and int(a[4]) > 0 and k not in E: E[k] = ((a[-1].strip(), '-') if a[-1].strip() != '-' and '|' not in a[-1] else (a[-2].strip(), a[-1])) + (float(a[11]), 'N')
TIL = os.environ.get('TILTF'); QN = 0
if TIL and os.path.exists(TIL):   # rows of the tilted search: only for sides without another row
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'tz')); import af_hfz as AZ
    EUQ = AZ.RU.charts(os.environ['ALLCH']); QCM = float(os.environ.get('QC', '6'))
    for l in open(TIL):
        a = l.rstrip('\n').split('\t'); p = a[0].split(':'); k = (p[1], p[3], p[4], a[2])
        if p[0].split('/')[-1] == PK and a[4] == 'closed' and k not in E: E[k] = (a[-1].strip(), '-', 2.4 * float(a[5].split()[1]), 'Q'); QN += 1
T = {}
for l in open(TF):
    if l.startswith('T '): a = l.rstrip('\n').split('|'); w = a[0].split(); T[int(w[1])] = (w[2], int(w[3]), int(w[4]), a[1].strip(), a[2].strip(), [t.split() for t in a[3].split(';') if t.strip()])
CT = collections.Counter()
class X: __slots__ = ('k', 'a', 'c', 'L', 'R', 's', 'n')
def text(x):
    if x.k == 'f': return '(.fin %s)' % x.a
    if x.k == 'c': return '(.cut %d (%d) %s %s)' % (x.a, x.c, text(x.L), text(x.R))
    if x.k == 't': return '(.tub 0x%x %s)' % (x.a, text(x.L))
    if x.k == 'o': return '(.own %s)' % text(x.L)
    return '(.prt 0x%x %s %s)' % (x.a[0], x.a[1], text(x.L))
def mk(k, a, c, L, R, s, n): x = X(); x.k, x.a, x.c, x.L, x.R, x.s, x.n = k, a, c, L, R, s, n; return x
def build(U, W, z, i, lo, hi, e, tds, st):
    if z[i] == 'c':
        a, c = int(z[i + 1]), int(z[i + 2]); h1, l2 = list(hi), list(lo); h1[a] = c; l2[a] = c; L, j = build(U, W, z, i + 3, lo, h1, e, tds, st); R, j = build(U, W, z, j, l2, hi, e, tds, st); return mk('c', a, c, L, R, L.s + R.s, L.n + R.n), j
    if st == 'top':
        if z[i] == 'o': L, j = build(U, W, z, i + 1, lo, hi, e, tds, 'own'); return mk('o', None, 0, L, None, L.s, L.n), j
        if z[i] != 'P': raise U.Unread('part %s' % z[i])
        L, j = build(U, W, z, i + 2, lo, hi, e, tds, 'tub'); return mk('P', tds[int(z[i + 1])], 0, L, None, L.s + .4, L.n), j
    if z[i] == 't':
        if st != 'tub': raise U.Unread('tube in an own tree')
        P = 0
        for a in range(6):
            n = int(z[i + 1 + a])
            if not 0 <= n < 2 ** 48: raise U.Unread('radius')
            P |= n << (48 * a)
        L, j = build(U, W, z, i + 7, lo, hi, e, tds, st); return mk('t', P, 0, L, None, L.s + .23, L.n), j
    K, t, j = U.leaf(z, i, lo, hi, e, CT); y = [q for q in z[i:j] if q.isalpha()]; f = next(q for q in y if q != 'e')
    if K not in W: raise U.Unread('kind %s' % K)
    s = .09 if f == 'm' else .15 if f in 'huvy' else .85 * (1 + y.count('r')) + .6 * y.count('M'); return mk('f', W[K] % t, 0, None, None, s, 1), j
class Side:
    def __init__(s, nm, D, L, tst, rg): s.rg = rg; s.nm, s.D, s.L, s.tst, s.o, s.j = nm, D, L, tst, [], 0
    def nx(s): s.j += 1; return '%s_%d' % (s.nm, s.j - 1)
    def pc(s, ty, x, st): q = s.nx(); s.o.append('noncomputable def t%s : %s := %s\ntheorem p%s : %s = true := by decide +kernel\n' % (q, ty, text(x), q, st % ('t' + q))); return 't' + q, 'p' + q
    def cut(s, x, lo, hi): return (lo, '(stI %s %d (%d))' % (hi, x.a, x.c)), ('(stI %s %d (%d))' % (lo, x.a, x.c), hi)
    def top(s, x, lo, hi):
        if x.s <= LIM or x.k == 'o' and x.n == 1: return s.pc('PT ' + s.rg, x, 'F2NG.ptB %s %s %%s %s %s' % (s.D, s.tst, lo, hi))
        if x.k == 'c': u, v = s.cut(x, lo, hi); a, pa = s.top(x.L, *u); b, pb = s.top(x.R, *v); return '(.cut %d (%d) %s %s)' % (x.a, x.c, a, b), '(HF1S.cutP %s %s)' % (pa, pb)
        if x.k == 'o': a, pa = s.own(x.L, lo, hi); return '(.own %s)' % a, '(HF1S.ownP %s)' % pa
        q = s.nx(); R = '(rY %s y%s)' % (s.D, q); s.o.append('noncomputable def y%s : Nat := 0x%x\nnoncomputable def d%s : TD := %s\ntheorem p%s : slWB %s %s %s d%s = true := by decide +kernel\n' % (q, x.a[0], q, x.a[1], q, R, lo, hi, q)); a, pa = s.nd(x.L, lo, hi, '0', '0', R, 'd' + q); return '(.prt y%s d%s %s)' % (q, q, a), '(HF1S.prtP p%s %s)' % (q, pa)
    def own(s, x, lo, hi):
        if x.s <= LIM or x.k == 'f': return s.pc('NT ' + s.rg, x, 'nodeB %s %s 0 tz tz Z0 X0 %%s %s %s 0' % (s.D, s.tst, lo, hi))
        u, v = s.cut(x, lo, hi); a, pa = s.own(x.L, *u); b, pb = s.own(x.R, *v); return '(.cut %d (%d) %s %s)' % (x.a, x.c, a, b), '(HF1S.cutW %s %s)' % (pa, pb)
    def nd(s, x, lo, hi, st, Y, R, d):
        if x.s <= LIM or x.k == 'f': return s.pc('NT2 ' + s.rg, x, 'node4 %s %s (tabM %s.M) %s %%s %s %s %s %s' % (R, s.tst, d, d, lo, hi, st, Y))
        if x.k == 'c': u, v = s.cut(x, lo, hi); a, pa = s.nd(x.L, *u, st, Y, R, d); b, pb = s.nd(x.R, *v, st, Y, R, d); return '(.cut %d (%d) %s %s)' % (x.a, x.c, a, b), '(HF1S.cutF %s %s)' % (pa, pb)
        q = s.nx(); s.o.append('theorem p%s : tbF %s %s %s (tabM %s.M) (xrT %s) (xiT %s) (xU 0x%x) = true := by decide +kernel\n' % (q, R, lo, hi, d, d, d, x.a)); a, pa = s.nd(x.L, lo, hi, '1', '0x%x' % x.a, R, d); return '(.tub 0x%x %s)' % (x.a, a), '(HF1S.tubF p%s %s)' % (q, pa)
OPT = '\n\nset_option autoImplicit false\nset_option linter.all false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\n\n'
os.makedirs('%s/GKM/%s' % (SR, ST), exist_ok=True); idx = open('%s/GKM/%s.idx' % (SR, ST), 'w'); op = open('%s/GKM/%s.open' % (SR, ST), 'w'); six = open('%s/GKM/%s.sidx' % (SR, ST), 'w'); why = collections.Counter(); CLIP = set(); s1, s2 = [], []; done = 0; tot = 0.; npc = 0
bx2 = lambda i, k: ('(GKN.clip D%d_%d.2)' if i in CLIP else 'D%d_%d.2') % (i, k)
OSX = 'open HA1.GK HA1.GK.TM2 GBQ1E1C WDL1 C14HD U0AN.G CLEBN1.HD F2NG C14HS C14HP GKN\n\n'
OQX = 'open Q2AF F2NG F2HD U0AN.G C14HD VCHD HA1.GK HA1.GK.TM2 C143L1 WDL1 WT1L GPH1 RCLOC.EdgeW RTM5 C14HS HF1S CLEBN1.HD\n\n'
def qside(i, k, s, v, fo, e):
    """side of one tube from a tree of tilted boxes, in a section of its own"""
    C, ch, po, _, _ = FO[fo]; lo = [max(0, v[q] - v[3 + q]) for q in range(3)]; hi = [v[q] + v[3 + q] for q in range(3)]; hi[2] = min(hi[2], ONE80) if i in CLIP else hi[2]; nm = '%s%d_%d' % (s.lower(), i, k); D, L = 'D%d_%d.1' % (i, k), bx2(i, k)
    try: sw, t = AZ.tree(e[0].split(), v[0], lo, hi, EUQ[ch], CT)
    except (AZ.Bad, AZ.RU.Unread, IndexError, ValueError) as x: raise KeyError('tilted: %s' % str(x)[:40])
    AZ.ZF[0] = True; o = []; tx, pf = AZ.split(sw, t, nm, D, L, 'GKN.' + C, 'U0ANC.%s.cd' % ch, 'true' if s == 'S' else 'false', o, QCM); st = 'leafImgD2 GKN.%s %s %s' % (C, D, L)
    return '\nend\n\nsection\n' + OQX + ''.join(x[1] for x in o) + 'theorem %s : %s ⊆ HDFIN.KW %s :=\n  GKN.q%s U0ANC.%s.lnk_chartAp (by decide +kernel) l%d_%d rfl rfl (by decide +kernel) (sw := %s) (t := %s) %s\n' % (nm, st if s == 'S' else 'K03HG.Cover.negSet (%s)' % st, po, s, ch, i, k, 'true' if sw else 'false', tx, pf) + '\nend\n\nsection\n' + OSX, 2.4 * t[-1]
def side(i, k, s, t, v, fo, dg):
    global npc
    C, ch, po, _, _ = FO[fo]; e = E.get((str(i), t[0], t[1] + str(dg), s)) or E.get((str(i), t[0], t[1], s))
    if e is None: raise KeyError('open side')
    if e[3] == 'Q': return qside(i, k, s, v, fo, e)
    tr, td, sec, tag = e; z = tr.split(); lo = [max(0, v[q] - v[3 + q]) for q in range(3)]; hi = [v[q] + v[3 + q] for q in range(3)]; new = tag == 'N'; U, WX = (UC, WRN) if new else (U6, WR); nm = '%s%d_%d' % (s.lower(), i, k); lk = ('%s.lnk_chartAp' if ch.startswith('C10DBL') else 'U0ANC.%s.lnk_chartAp') % ch
    st = 'leafImgD2 %s D%d_%d.1 %s' % (C, i, k, bx2(i, k)); hd = 'theorem %s : %s ⊆ HDFIN.KW %s :=\n  GKN.%s%s %s ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ l%d_%d rfl rfl (by decide +kernel) ' % (nm, st if s == 'S' else 'K03HG.Cover.negSet (%s)' % st, po, 'x' if new else 't', s, lk, i, k)
    prt = 'P' in z or 'o' in z
    if not prt: z = ['o'] + z if 't' not in z else z
    if 'P' in z and U6.wide(td): raise KeyError('wide side')
    if not ('P' in z or 'o' in z): raise KeyError('tube without parts')
    x, j = build(U, WX, z, 0, lo, hi, 6, U.tdp(td) if 'P' in z else (), 'top')
    if j != len(z): raise U.Unread('tokens left')
    if sec <= LIM + .5 or x.n == 1 and x.k == 'o': return hd + '(s := %s) (by decide +kernel)\n' % text(x), sec
    S = Side(nm, 'D%d_%d.1' % (i, k), bx2(i, k), '(tstG %s.eU (%s %s (LN5.cZ %s) %s))' % (C, 'HF1S.tXZ' if new else 'tGZ', C, lk, 'true' if s == 'S' else 'false'), 'HF1S.RG3' if new else 'RG0'); a, pr = S.top(x, S.L + '.lo', S.L + '.hi'); npc += S.j; return ''.join(S.o) + hd + '(s := %s) %s\n' % (a, pr), sec + .05 * S.j
kN80 = lambda a, b, c: tuple(('HD45.MixKit80.K%d' if K80 else 'K%d') % x for x in (a, b, c))
def ktree(s):
    """(.leaf m x y) | (.n1 a b) | .drop -> nested tuples ('l', text) / (k, a, b), with the number of boxes"""
    tk = re.findall(r'\(|\)|[^\s()]+', s); p = [0]
    def go():
        if tk[p[0]] != '(': q = tk[p[0]]; p[0] += 1; return ('l', q, 1)
        p[0] += 1; h = tk[p[0]]; p[0] += 1
        if h.startswith('.n'): a = go(); b = go(); assert tk[p[0]] == ')'; p[0] += 1; return (int(h[2:]), a, b, a[-1] + b[-1])
        x = [h]
        while tk[p[0]] != ')':
            if tk[p[0]] == '(': x.append('(%s)' % tk[p[0] + 1]); assert tk[p[0] + 2] == ')'; p[0] += 3
            else: x.append(tk[p[0]]); p[0] += 1
        p[0] += 1; return ('l', '(%s)' % ' '.join(x), 1)
    r = go(); assert p[0] == len(tk); return r
def ktx(n): return n[1] if n[0] == 'l' else '(.n%d %s %s)' % (n[0], ktx(n[1]), ktx(n[2]))
def cp80(c, dg):
    """the polynomials at 2^80 up to the degree of the check, the rest in the radius"""
    nd = {1: 4, 2: 10, 3: 20, 4: 35}[dg]; sx = c['SX']; o = []
    for j in range(11):
        z = [[v << sx for v in x] for x in c['X'][j]]; r = [c['rad'][j + 11 * k] + sum(map(abs, z[k][nd:])) for k in (0, 1)]; o.append('⟨%s, %s, %d, %d⟩' % (ll(z[0][:nd]), ll(z[1][:nd]), r[0], r[1]))
    return '[' + ', '.join(o) + ']'
CAPT = float(os.environ.get('CAPT', '300')); nT = 0
def kill(i, n, tr, dg, sp, gR, gM, cd, ds, tdef=None, per=.62):
    """theorem k<i> from pieces"""
    z = '.leaf 100000' in tr; f = ('tC' if SCA else 'tB') if sp is None else 'tZ' if z else 'tT'; pq = ('%s_pd' % n, '%s_hd' % n) if K80 else ('%s_pc' % n, '%s_h' % n); ar = '%d%s %s %s %s_cp %s_Ds' % (dg, '' if sp is None else ' ' + sp, *pq, n, n); o = ['noncomputable def %s_Ds : List (KDataT × LBoxK) := %s\n' % (n, ds), 'theorem q%d_p : GKN.polOK %d K%d K%d K%d %s_pc %s_h %s_rR %s_rI %s_X %s_cp = true := by decide +kernel\n' % (i, dg, gR, gM, cd, *([n] * 6))]; c = [0]
    kt_ = ktree(tr); big = tdef is not None and not K80 and kt_[-1] * per > CAPT; tm = [[], 0.]; pre = {}
    def flT():
        global nT
        if not tm[0]: return
        m = 'GKM.%s.T%d' % (ST, nT); tx = ''.join(x[1] for x in tm[0]); open('%s/GKM/%s/T%d.lean' % (SR, ST, nT), 'w').write('import GKN.L7\n' + ('import GKN.S3\n' if SCA else '') + ('import GKN.Z2\n' if z else '') + OPT + '/-! %s (searched anew): pieces of the tree of pair certificate %d of %s (own copies of its data) -/\n\nnamespace %s\n\n' % (m, i, ST, m) + OK_ + tdef + tx + '\nend %s\n\n' % m + ''.join('#print axioms %s.%s\n' % (m, x[0]) for x in tm[0])); s1.append((m, tm[1] + 2.)); TMO.setdefault(i, []).append(m); tm[0], tm[1] = [], 0.; nT += 1
    def go(x, B):
        if x[-1] <= NB or x[0] == 'l':
            if big:
                j = c[0]; c[0] += 1; w = x[-1] * per + .1
                if tm[0] and tm[1] + w > MC: flT()
                tm[0].append(('q%d_%d' % (i, j), 'noncomputable def q%d_%dt : KT := %s\ntheorem q%d_%d : GKN.%s %s q%d_%dt %s = true := by decide +kernel\n' % (i, j, ktx(x), i, j, f, ar, i, j, B))); tm[1] += w; m = 'GKM.%s.T%d.' % (ST, nT); return m + 'q%d_%dt' % (i, j), m + 'q%d_%d' % (i, j)
            j = c[0]; c[0] += 1; o.append('noncomputable def q%d_%dt : KT := %s\ntheorem q%d_%d : GKN.%s %s q%d_%dt %s = true := by decide +kernel\n' % (i, j, ktx(x), i, j, f, ar, i, j, B)); return 'q%d_%dt' % (i, j), 'q%d_%d' % (i, j)
        a, pa = go(x[1], '(lB%d %s)' % (x[0], B)); b, pb = go(x[2], '(rB%d %s)' % (x[0], B)); return '(.n%d %s %s)' % (x[0], a, b), '(GKN.%s%d (by decide +kernel) %s %s)' % (f, x[0], pa, pb)
    if K80:
        o[1] = 'theorem q%d_p : GKN.head80 %d %s %s %s %s_pc %s_h %s_rR %s_rI %s_X %s_c8 %s_pd %s_hd %s_cp = true := by decide +kernel\n' % (i, dg, *kN80(gR, gM, cd), *([n] * 9))
    a, pr = go(kt_, 'HDP1.KL2.Bx.top'); flT(); o.append('noncomputable def %s_tr : KT := %s\n' % (n, a)); hd = 'K%d K%d K%d %s_pc %s_h %s_rR %s_rI %s_X %s_cp %s_Ds %s_tr' % (gR, gM, cd, *([n] * 8))
    if z: ZC.add(i); assert not K80 and i not in CLIP; o.append('theorem k%d : GKN.killZ %d %s %s = true := GKN.kZ_mk q%d_p %s\n' % (i, dg, sp, hd, i, pr)); return ''.join(o), c[0]
    if K80: o.append('theorem k%d : GKN.%s %s %s %s %s_pc %s_h %s_rR %s_rI %s_X %s_c8 %s_pd %s_hd %s_cp %s_Ds %s_tr = true := GKN.k80_mk q%d_p %s\n' % (i, 'killB80 %d' % dg if sp is None else 'killT80 %d %s' % (dg, sp), *kN80(gR, gM, cd), *([n] * 11), i, pr)); return ''.join(o), c[0]
    o.append('theorem k%d : %s %s = true := GKN.%s q%d_p %s\n' % (i, ('killC %d' if SCA else 'killB %d') % dg if sp is None else 'killT %d %s' % (dg, sp), hd, ('killC_mk' if SCA else 'killB_mk') if sp is None else 'killT_mk', i, pr)); return ''.join(o), c[0]
TMO = {}
CL = []; i = -1
for l in open(G):
    if '"cert"' not in l[:20]: continue
    i += 1
    if i in T and (IDS is None or i in IDS): CL.append((RK.get(i, 10 ** 6), i, l))
CL.sort(key=lambda x: x[:2]); curS, wS, nS = [], 0., 0; pend = []; curJ, wJ, nJ, iJ = [], 0., 0, set(); curP, wP, nP, s0 = [], 0., 0, []
OS = 'open HA1.GK HA1.GK.TM2 GBQ1E1C WDL1 C14HD U0AN.G CLEBN1.HD F2NG C14HS C14HP GKN\n\n'; OK_ = 'open HDP1.KL2 GKF MixTM5 MixTMKits5 FLW494 WDL1 C14HD U0AN.G CLEBN1.HD F2NG HA1.GK HA1.GK.TM2 GBQ1E1C GKN\n\n'
def flushP():
    global curP, wP, nP
    if not curP: return
    m = 'GKM.%s.P%d' % (ST, nP); hi = any('GKN.x' in x[1] or 'HF1S.tXZ' in x[1] for x in curP)
    open('%s/GKM/%s/P%d.lean' % (SR, ST, nP), 'w').write('import GKN.L7\nimport HF1S.SplitV3\n%s%s%s%s' % ('import GKN.S3\n' if SCA else '', 'import GKN.Z2\n' if any(x[0] in ZC for x in curP) else '', 'import GKN.E6\nimport HD45.MixKitS80W224V1\n' if K80 else '', ('import GKN.M1\n' if hi else '') + ('import GKN.Q1\n' if any('GKN.q' in x[1] and 'KW' in x[1] and OQX in x[1] for x in curP) else '')) + OPT + '/-! %s (searched anew): %d PAIR CERTIFICATES OF %s CLOSED BY MASS, SIZE AND THE KILL NODE: the certificate set and its sign partner lie in `HDFIN.KW p` (all kernel checks short) -/\n\nnamespace %s\n\n' % (m, len(curP), ST, m) + 'section\n' + OS + '\n'.join(x[1] for x in curP) + '\nend\n\nsection\n' + OK_ + ''.join(x[2] for x in curP) + 'end\n\nend %s\n\n' % m + ''.join('#print axioms %s.c%d\n' % (m, x[0]) for x in curP))
    s0.append((m, wP)); curP = []; wP = 0.; nP += 1
def flushS():
    global curS, wS, nS
    if not curS: return
    m = 'GKM.%s.S%d' % (ST, nS); hi = any('GKN.x' in x or 'HF1S.tXZ' in x for x in curS); names = re.findall(r'^theorem ([sn]\d+_\d+) :', '\n'.join(curS), re.M)
    open('%s/GKM/%s/S%d.lean' % (SR, ST, nS), 'w').write('import GKN.K4\nimport HF1S.SplitV3\n%s%s' % ('import GKN.S3\n' if SCA else '', ('import GKN.M1\n' if hi else '') + ('import GKN.Q1\n' if any(OQX in x for x in curS) else '')) + OPT + '/-! %s (searched anew): tubes of pair certificates of %s, both sides closed by the kill node (long sides in small kernel checks) -/\n\nnamespace %s\n\nsection\nopen HA1.GK HA1.GK.TM2 GBQ1E1C WDL1 C14HD U0AN.G CLEBN1.HD F2NG C14HS C14HP GKN\n\n' % (m, ST, m) + '\n'.join(curS) + '\nend\n\nend %s\n\n' % m + ''.join('#print axioms %s.%s\n' % (m, x) for x in names))
    six.write('%s\t%s\n' % (m, ' '.join(sorted(set(re.findall(r'def D(\d+)_\d+ :', '\n'.join(curS))), key=int)))); s1.append((m, wS)); curS = []; wS = 0.; nS += 1
def flushJ():
    global curJ, wJ, nJ, iJ
    if not curJ: return
    m = 'GKM.%s.J%d' % (ST, nJ); clip = any(x[0] in CLIP for x in curJ)
    open('%s/GKM/%s/J%d.lean' % (SR, ST, nJ), 'w').write(''.join('import %s\n' % x for x in ['GKN.L7'] + (['GKN.S3'] if SCA else []) + (['GKN.Z2'] if any(x[0] in ZC for x in curJ) else []) + (['GKN.E6', 'HD45.MixKitS80W224V1'] if K80 else []) + sorted(iJ, key=lambda q: (q.rsplit('.', 1)[1][0], int(q.rsplit('.', 1)[1][1:])))) + OPT + '/-! %s (searched anew): %d PAIR CERTIFICATES OF %s CLOSED BY MASS, SIZE AND THE KILL NODE: the certificate set and its sign partner lie in `HDFIN.KW p` -/\n\nnamespace %s\n\nopen HDP1.KL2 GKF MixTM5 MixTMKits5 FLW494 WDL1 C14HD U0AN.G CLEBN1.HD F2NG HA1.GK HA1.GK.TM2 GBQ1E1C GKN\n\n' % (m, len(curJ), ST, m) + ''.join(x[1] for x in curJ) + 'end %s\n\n' % m + ''.join('#print axioms %s.c%d\n' % (m, x[0]) for x in curJ))
    s2.append((m, wJ)); curJ = []; wJ = 0.; nJ += 1; iJ = set()
DD = {}
for _, i, l in CL:
    c = json.loads(l); rc = c; c = OC[i] if K80 else c; fo, dg, nb, p, tr, TU = T[i]; C, ch, po, cl, sp = FO[fo]; hh = hashlib.sha256(json.dumps([c['pc'], c['h'], c['rad'], c['X'], c['cfg'], c.get('W', 160), c.get('S', 64), c.get('SX', 20)]).encode()).hexdigest()[:20]
    if any(int(t[4]) + int(t[7]) > ONE80 for t in TU):
        if c['pc'][2] + abs(c['h'][2]) > 2 ** c.get('S', 64): why['tau above 1'] += 1; op.write('%d\t%s\t%s\ttau above 1\n' % (i, fo, hh)); continue
        CLIP.add(i)
    it = []
    try:
        for k, t in enumerate(TU):
            v = [int(x) for x in t[2:]]; pc, hb, cR, cI, r, V = v[:3], v[3:6], v[6:12], v[12:18], v[18:24], v[24:]; f3 = lambda x: '(GKN.i3 %s)' % ' '.join(map(lit, x)); f6 = lambda x: '(GKN.i6 %s)' % ' '.join(map(lit, x))
            tx = 'noncomputable def D%d_%d : KDataT × LBoxK := GKN.tb %s %s %s %s %s %s %s %s\n  (GKN.v12 %s)\n' % (i, k, C, f3(pc), f3(hb), f3([max(0, pc[q] - hb[q]) for q in range(3)]), f3([pc[q] + hb[q] for q in range(3)]), f6(cR), f6(cI), f6(r), ' '.join(f3(V[3 * a:3 * a + 3]) for a in range(12)))
            DD[i, k] = tx
            tx += 'theorem l%d_%d : LeafN %s D%d_%d.1 %s := leafN_of rfl rfl (fun _ => rfl) (by decide +kernel)\n' % (i, k, C, i, k, bx2(i, k)); se = .3
            for s in 'SN': a, b = side(i, k, s, t, v, fo, dg); tx += a; se += b + .2
            it.append((k, tx, se))
    except (KeyError, U6.Unread, UC.Unread) as e: why[str(e)[:30]] += 1; op.write('%d\t%s\t%s\t%s\n' % (i, fo, hh, str(e)[:60])); continue
    mo = {}; sec = 1. + nb * (.62 if dg >= 3 else .48); ss = sum(x[2] for x in it); one = sec + ss <= ONE
    for k, tx, se in it:
        tot += se
        if one: mo[k] = None; continue
        if curS and wS + se > MC: flushS()
        curS.append(tx); wS += se; mo[k] = 'GKM.%s.S%d' % (ST, nS)
    gR, gM, cd, yd = c['cfg']; Wd = c.get('W', 160); bx = width([z for x in c['X'] for z in x]); n = 'c%d' % i
    s = 'noncomputable def %s_pc : List Int := %s\nnoncomputable def %s_h : List Int := %s\nnoncomputable def %s_rR : List Nat := %s\nnoncomputable def %s_rI : List Nat := %s\n' % (n, ll(c['pc']), n, ll(c['h']), n, ll(c['rad'][:11]), n, ll(c['rad'][11:]))
    s += 'noncomputable def %s_Xn : List (Nat × Nat) := [%s]\n' % (n, ',\n '.join('(%d, %d)' % (packN(cd, x[0], bx), packN(cd, x[1], bx)) for x in c['X']))
    s += 'noncomputable def %s_X : List MixTM5.CT := %s_Xn.map (ctN (pos %d %d %d %d) %d %d)\n' % (n, n, Wd, cd, *WEIGHTS[cd], bx, c.get('SX', 20))
    s += 'noncomputable def %s_cp : List CP := %s\n' % (n, cps(p)); N = len(TU)
    if K80: s += 'noncomputable def %s_c8 : List CP := %s\nnoncomputable def %s_pd : List Int := %s\nnoncomputable def %s_hd : List Int := %s\n' % (n, cp80(c, dg), n, ll(rc['pc']), n, ll(rc['h']))
    pf = lambda k: mo[k] + '.' if mo[k] else ''; ds = '[%s]' % ', '.join('%sD%d_%d' % (pf(k), i, k) for k in range(N)); fc = lambda x: ''.join('(fcons %s%s%d_%d ' % (pf(k), x, i, k) for k in range(N)) + 'fnil' + ')' * N
    td_ = ''.join(DD.get((i, k), '') for k in range(N)) + s[:s.index('noncomputable def %s_Xn' % n)] + 'noncomputable def %s_cp : List CP := %s\n' % (n, cps(p)) + 'noncomputable def %s_Ds : List (KDataT × LBoxK) := [%s]\n' % (n, ', '.join('D%d_%d' % (i, k) for k in range(N))); per = .62 if dg >= 3 else .48; kt, kn = kill(i, n, tr, dg, sp, gR, gM, cd, ds, None if one else td_, per); s += kt; npc += kn; sec += .1 * kn
    if i in TMO: iJT = TMO[i]; tot += sec - .1 * kn; sec = 1. + .15 * kn
    if K80: s += 'theorem c%d (T : C143L1.LBox) (Rg : ℝ → ℝ → ℝ → Prop) : HD45.%s.certSetF %s %s %s %s_pc %s_h %s_rR %s_rI %s_X T Rg ⊆ HDFIN.KW %s ∧ K03HG.Cover.negSet (HD45.%s.certSetF %s %s %s %s_pc %s_h %s_rR %s_rI %s_X T Rg) ⊆ HDFIN.KW %s :=\n  GKN.%s80%s %s_lok (show 4 ≤ %s.L.D by decide) rfl rfl%s k%d %s\n    %s\n    %s T Rg\n\n' % (i, FN[fo], *kN80(gR, gM, cd), *([n] * 5), po, FN[fo], *kN80(gR, gM, cd), *([n] * 5), po, cl, 'c' if i in CLIP else '', kN80(gR, gM, cd)[1], kN80(gR, gM, cd)[1], ' (by decide +kernel)' if i in CLIP else '', i, fc('l'), fc('s'), fc('n'))
    else: s += 'theorem c%d (T : C143L1.LBox) (Rg : ℝ → ℝ → ℝ → Prop) : HD45.%s.certSetF K%d K%d K%d %s_pc %s_h %s_rR %s_rI %s_X T Rg ⊆ HDFIN.KW %s ∧ K03HG.Cover.negSet (HD45.%s.certSetF K%d K%d K%d %s_pc %s_h %s_rR %s_rI %s_X T Rg) ⊆ HDFIN.KW %s :=\n  %s K%d_lok %s rfl rfl%s k%d %s\n    %s\n    %s T Rg\n\n' % (i, FN[fo], gR, gM, cd, *([n] * 5), po, FN[fo], gR, gM, cd, *([n] * 5), po, cl + ('c' if i in CLIP else 'z' if i in ZC else ''), gM, 'le44' if gM == 4 else '(show 4 ≤ K%d.L.D by decide)' % gM, ' (by decide +kernel)' if i in CLIP else '', i, fc('l'), fc('s'), fc('n'))
    if one:
        if curP and wP + sec + ss > MC: flushP()
        curP.append((i, ''.join(x[1] for x in it), s)); wP += sec + ss; tot += sec; done += 1; idx.write('GKM.%s.P%d\t%d\t%s\t%.0f\t%d\t%s\n' % (ST, nP, i, fo, sec + ss, N, hh)); continue
    if curJ and wJ + sec > MC: flushJ()
    curJ.append((i, s)); iJ |= set(x for x in mo.values() if x) | set(TMO.get(i, [])); wJ += sec; tot += sec; done += 1; idx.write('GKM.%s.J%d\t%d\t%s\t%.0f\t%d\t%s\n' % (ST, nJ, i, fo, sec + sum(x[2] for x in it), N, hh))
flushS(); flushJ(); flushP(); six.close(); idx.close(); op.close(); open('%s/GKM/%s.stage1' % (SR, ST), 'w').write(''.join('%s\t%.0f\n' % x for x in s0 + s1)); open('%s/GKM/%s.stage2' % (SR, ST), 'w').write(''.join('%s\t%.0f\n' % x for x in s2))
print(ST, 'certificates', len(CL), 'printed', done, 'whole modules', len(s0), 'side modules', len(s1), 'join modules', len(s2), 'pieces', npc, 'cut at tau = 1', len(CLIP), 'hours %.1f' % (tot / 3600), 'longest module %.0f' % max([x[1] for x in s0 + s1] or [0]), 'not printed', dict(why))
