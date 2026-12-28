#!/usr/bin/env python3
"""rep_xm_v1.py ERRS LINES ENGINE CHARTS EMPTY SRCROOT OUTROOT WORK NP [engine options ..] (2026-12-24; input 3, hD): repair of refused blocks of printed certificates (gen_xm_v1.py).
ERRS: lines "<module> <line>" = theorem refused by the kernel; SRCROOT/<module>.lean the printed part.  Each refused block (theorem `<x>b : kpB F p T Z loA HQ <x> <af> <lo> <hi> = true`) is searched again by the engine (fold31, option reg=) on exactly its region, with larger margins, and its tree `<x>` is written again under the same name; everything else of the part stays word for word.
Refused contraction steps (`coB`) are named and left.  OUTROOT/<module>.lean: the new parts; WORK/{lines,regs,row}.txt; prints a table: module, block, engine price, leaves."""
import sys, os, re, subprocess, collections, multiprocessing as mp
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.setrecursionlimit(20000)
os.environ.setdefault('NDIR', '384'); os.environ.setdefault('RWID', '2e-3')
import kt_libG6 as K, klf as LK, numr_v1 as N, xey_tree_v1 as XE, inspect
errs, lines, eng, charts, empty, srcr, outr, work, NP = sys.argv[1:10]; NP = int(NP); more = sys.argv[10:]; SC = 1 << 80; os.makedirs(work, exist_ok=True)
G = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'gen_xm_v1.py')).read(); DOUBT = [0]; W_ = {}
exec(G[G.index('def sign(q, a, b, sw):'):G.index('D = {}\nfor ln in open(lines):')], globals())
_leaf = K.leaf
def leaf(z, i, cnt):
    if z[i] == 'i':
        cnt['sharp'] += 1
        if i + 1 < len(z) and z[i + 1] in ('0', '1'): return '(.inr %s)' % ('true' if z[i + 1] == '1' else 'false'), i + 2          # engine 33: the sign is in the row
        return '?', i + 1
    t, j = _leaf(z, i, cnt); return '(.inl %s)' % t, j
K.leaf = leaf
src = inspect.getsource(K.tree); a = src.index("    a0 = ("); b = src.index("    def reg(i):"); src = 'def tree_from(z, cnt, a0, b0):\n    p = 0; sw = z[0] == "1"; Lo, Hi = [-SC] * 3, [SC, SC, SC if XT[0] is None else XT[0]]\n' + src[b:]
exec(compile(src, 'tree_from', 'exec'), K.__dict__)
def ival(s):
    """box corner expression -> three integers"""
    s = s.strip()
    while s.startswith('(') and s.endswith(')') and bal(s, 0) == len(s): s = s[1:-1].strip()
    if s == 'loA': return [-SC] * 3
    if s == 'hiA': return [SC] * 3
    w = toks(s)
    if w[0] == 'i3': return [int(x.strip('()')) for x in w[1:4]]
    if w[0] == 'stI': v = ival(w[1]); v[int(w[2])] = int(w[3].strip('()')); return v
    if w[0] == 'EFXL.hiV': return [SC] * 3
    raise SystemExit('box ' + s[:80])
def bal(s, k):
    d = 0
    for e in range(k, len(s)):
        d += s[e] in '(⟨'; d -= s[e] in ')⟩'
        if d == 0: return e + 1
def toks(s):
    out, i = [], 0
    while i < len(s):
        if s[i] == ' ': i += 1; continue
        e = bal(s, i) if s[i] in '(⟨' else next((k for k in range(i, len(s)) if s[k] == ' '), len(s)); out.append(s[i:e]); i = e
    return out
C = {}
for l in open(lines):
    n = l.split(' ', 1)[0]
    if n not in C: C[n] = l.rstrip('\n').split(' ')
E = collections.defaultdict(set)
for l in open(errs):
    w = l.split()
    if len(w) == 2: E[w[0]].add(int(w[1]))
J, left = [], []
for m in sorted(E):
    L = open(os.path.join(srcr, m.replace('.', '/') + '.lean')).read().split('\n'); q = re.match(r'(\w+)\.(\w+)\.(\w+)\.M(\d+)c(\d+)s\d+$', m); nm = 'KX.%s.M%s.%s' % (q.group(3), q.group(4), q.group(5)); assert nm in C, nm
    for n in sorted(E[m]):
        t = L[n - 1]; g = re.match(r'theorem (\S+)b : (kpB .*) (\S+) (⟨.*?⟩) (.*) = true := by decide \+kernel$', t)
        if not g or g.group(3) != g.group(1): left.append((m, n, t[:90])); continue
        af = g.group(4)[1:-1].split(', '); a = tuple(int(x.strip('()')) for x in af[1:]); lo, hi = [ival(x) for x in toks(g.group(5))]
        J.append(dict(mod=m, line=n, blk=g.group(1), nm=nm, sg='S' if g.group(1)[0] == 'S' else 'N', sw=af[0] == 'true', a=a, box=(lo[0], hi[0], lo[1], hi[1], lo[2], hi[2])))
        assert L[n - 2].startswith('noncomputable def %s : ' % g.group(1)), L[n - 2][:60]
        J[-1]['aq'] = 'U0AK.SQ.AQ' in L[n - 2][:200]
print('refused blocks', len(J), 'in', len(E), 'parts; other refused theorems', len(left)); [print('  LEFT', x) for x in left[:20]]
fl = open(os.path.join(work, 'lines.txt'), 'w'); fr = open(os.path.join(work, 'regs.txt'), 'w')
for k, j in enumerate(J):
    c = C[j['nm']][:]; c[1] = j['sg']; c[5] = str(k); c[12:18] = ['-1', '-1', '-1', '1', '1', '1']; fl.write(' '.join(c) + '\n'); cs, al, be, cd, ga, de, ep = j['a']; l0, h0, l1, h1, l2, h2 = j['box']
    assert not j['sw']; m1, w1, m2, w2 = l1 + h1, h1 - l1, l2 + h2, h2 - l2
    r = [cs + be * m1 // (2 * SC), al, -(-be * w1 // SC), cd + (de * m1 + ep * m2) // (2 * SC), ga, de * w1 // SC, -(-ep * w2 // SC), l0, h0]; j['reg'] = r; fr.write(' '.join(map(str, r)) + '\n')
fl.close(); fr.close()
def run(k):
    d = os.path.join(work, 'r%d' % k); open(d + '.in', 'w').write(open(os.path.join(work, 'lines.txt')).read().split('\n')[k] + '\n')
    BASE = 'lean=1 uni=0 uk=0 tube=7 yown=1 sw=1 rsv=.003 top=.97 dep=60 aff=3 verb=2 siz=1 hv=1 mgn=1.03 spv=1 gv=2 lvp=1 mrk=1 mir=1 sq=1 ocr=.3 crat=.4 trs=1 rdep=24 pbud=60000 hvp=20 kwn=1 xiv=1 mass=0 mgq=2 xsh=1 xan=8 xcp=1'.split() + (['mgz=1.45'] if 'fold34' in eng else [])          # fold34: margin of a contraction by the plain numbers 0 .. 4
    subprocess.run([eng, charts, empty, d + '.tsv', 'cert=' + d + '.in', 'reg=' + os.path.join(work, 'regs.txt')] + BASE + more + ([] if J[k]['aq'] else ['sq=0']), stdout=open(d + '.log', 'w'), stderr=subprocess.STDOUT, env=dict(os.environ, RCM='1.01', OMP_NUM_THREADS='1', OMP_STACKSIZE='256M', REFN='0'), timeout=1200)
    w = open(d + '.tsv', encoding='latin1').read().split('\n')[0].split('\t'); j = J[k]
    if w[4] != 'closed': return k, None, w[5], 0
    cnt = collections.Counter(); c = C[j['nm']]; K.ARI[:] = ['AZ', 'arZ']; K.V1BAD[0] = int(c[8]) < int(c[11]); K.RU.certs.sw, K.RU.certs.set = 0, False; K.REL[0] = True; K.XT[0] = SC; _, _, _, _, pc, h, P = N.parse(' '.join(c))
    try: _, t = K.tree_from(w[-1].split(), cnt, j['a'], j['box']); t = fix(t, j['a'], j['box'], (pc, h, P), False); return k, K.text(False, t), w[5], (cnt['F'], K.ARI[0], round(t[-1]))
    except K.Bad as e: return k, None, 'print: %s' % e, 0
R = {}
with mp.get_context('fork').Pool(NP) as P_:
    for k, t, c, n in P_.imap_unordered(run, range(len(J)), 1): R[k] = (t, c, n)
bad = 0; new = collections.defaultdict(list)
for k, j in enumerate(J):
    t, c, n = R[k]
    if t is None or (n[1] != 'AZ' and not j['aq']): bad += 1; print('  OPEN', j['mod'], j['blk'], c, n); continue
    new[j['mod']].append((j, t, c, n))
for m, L0 in new.items():
    f = m.replace('.', '/') + '.lean'; L = open(os.path.join(srcr, f)).read().split('\n')
    if any(J[k]['mod'] == m and (R[k][0] is None or (R[k][2][1] != 'AZ' and not J[k]['aq'])) for k in range(len(J))): continue
    for j, t, c, n in L0:
        h = L[j['line'] - 2]; i = h.index(' := '); L[j['line'] - 2] = h[:i] + ' := ' + t; print('%s\t%s\t%s\t%d leaves' % (m, j['blk'], c, n[0]))
    p = os.path.join(outr, f); os.makedirs(os.path.dirname(p), exist_ok=True); open(p, 'w').write('\n'.join(L)); q0 = re.sub(r's\d+$', 'p0', m).replace('.', '/') + '.lean'
    if not os.path.exists(os.path.join(outr, q0)): open(os.path.join(outr, q0), 'w').write(open(os.path.join(srcr, q0)).read())
print('parts written', len([m for m in new]), 'blocks repaired', sum(len(x) for x in new.values()), 'open', bad)
