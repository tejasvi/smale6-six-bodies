"""The Lean texts of a square near a zero weight: base data, boxes, checks, and the closing file."""
import math, re
from fractions import Fraction as F
P, K, KD = 128, 6, 2; ONE = 1 << P; S3H = math.isqrt(3 << 2 * P - 2)      # precision, order, order of the derivatives, sqrt(3) / 2 rounded down
CHUNK = 12          # solutions in one check
point = lambda n: '(p%d0 %d 0)' % (n < 0, abs(n))
OPS = 'Smale6AllMasses.C41PfaffOps Smale6AllMasses.C41PfaffTreeOps'; SN1 = 'Smale6AllMasses.C41PfaffSmallN1Ops'
def place(q):
    """centre and half width of a square out of its name: uP21_vP43_h6 is the centre (21/64, 43/64) with half width 1/64, each _q.. one of its quarters"""
    m = re.match(r'C41T_P[MP]_u([PM])(\d+)_v([PM])(\d+)_h(\d+)((?:_q[01][01])*)$', q); h = int(m[5]); u, v = (F(int(a) * (1 if s == 'P' else -1), 2 ** h) for s, a in ((m[1], m[2]), (m[3], m[4])))
    for a, b in re.findall(r'_q([01])([01])', m[6]): h += 1; u += F(2 * int(a) - 1, 2 ** h); v += F(2 * int(b) - 1, 2 ** h)
    return u, v, F(1, 2 ** h)
def whole(x): n = x * ONE; assert n.denominator == 1; return n.numerator
class Square:
    """a square with its tree of cuts; old: the form of the check of the pairs before it knew a second reference body (nine squares); boxes: (e, m, number of single solutions, pairs, groups of four, small ones, ones that go to infinity) for each box: its tau1 interval has half width h = (dx - 1) 2^e and centre (2 m + 1) h"""
    def __init__(s, name, tree, boxes, old=False):
        s.name, s.ns, s.boxes, s.old = name, 'Smale6AllMasses.%s.' % name, boxes, old; s.word = tree.split(); s.regions, s.outside, s.at = [], [], {}; u, v, h = place(name); s.root = s.read(u, h, v, h); assert not s.word
    def read(s, x, dx, v, dv):
        w = s.word.pop(0); n = dict(kind=w[0], x=x, dx=dx, v=v, dv=dv)
        if w == 'x': n['L'] = s.read(x - dx / 2, dx / 2, v, dv); n['R'] = s.read(x + dx / 2, dx / 2, v, dv)
        elif w == 'v': n['L'] = s.read(x, dx, v - dv / 2, dv / 2); n['R'] = s.read(x, dx, v + dv / 2, dv / 2)
        elif w == 'o': n['number'] = len(s.outside); s.outside.append(n)
        else:
            L = [i for p in w[1:].split(',') for i in range(int(p.split('-')[0]), int(p.split('-')[-1]) + 1)]
            for i in L: s.at[i] = (x, dx)
            n['tau'] = s.join([(*s.tau(i), i) for i in L]); n['number'] = len(s.regions); s.regions.append(n)
        return n
    def tau(s, i): e, m = s.boxes[i][:2]; h = (whole(s.at[i][1]) - 1) << e; return (2 * m + 1) * h, h
    def join(s, L):
        if len(L) == 1: return dict(t=L[0][0], dt=L[0][1], box=L[0][2])
        h = len(L) // 2; a, b = s.join(L[:h]), s.join(L[h:]); lo, hi = a['t'] - a['dt'], b['t'] + b['dt']; assert a['t'] + a['dt'] == b['t'] - b['dt']; return dict(t=(lo + hi) // 2, dt=(hi - lo) // 2, L=a, R=b)
    parts = lambda s, i, k: -(-s.boxes[i][2 if k == 'A' else 6] // CHUNK)
    def files(s):
        """the names of all files, in the order of the closing file"""
        out = ['Anc'] + ['D%d' % i for i in range(len(s.boxes))] + ['PE']
        for i in range(len(s.boxes)): out += ['P%dS' % i] + ['P%d%s%d' % (i, k, j) for k in 'AB' for j in range(s.parts(i, k))]
        return out + ['Final']
    def base(s): return '\n'.join(['import C41PfaffSmallN1Ops_v1', 'namespace %sAnc' % s.ns, 'noncomputable def tP : Nat := %d' % P, 'noncomputable def tK : Nat := %d' % K, 'noncomputable def tKd : Nat := %d' % KD, 'noncomputable def tS3h : Nat := %d' % S3H, 'end %sAnc' % s.ns, ''])
    def regions_text(s):
        """what lies outside, and that every region lies over its tau1 interval"""
        L = ['import C41PfaffSmallN1Ops_v1', 'import %s_Anc' % s.name, 'namespace %sPE' % s.ns, 'open TTR41CX.T1 %s %s %sAnc' % (OPS, SN1, s.ns)]
        L += ['theorem chk_emp_%d : checkOutsideD_R2N1 tP tK false true %s %s %d %d = true := by decide +kernel' % (n['number'], point(whole(n['x'])), point(whole(n['v'])), whole(n['dx']), whole(n['dv'])) for n in s.outside]
        L += ['theorem chk_cov_box_%d : checkTau1Covers tP false %s %s %d %d %s %d = true := by decide +kernel' % (n['number'], point(whole(n['x'])), point(whole(n['v'])), whole(n['dx']), whole(n['dv']), point(n['tau']['t']), n['tau']['dt']) for n in s.regions]
        return '\n'.join(L + ['end %sPE' % s.ns]) + '\n'
    def structure(s, i):
        a = 'sy_%d x0_%d tau1_%d dx_%d dtau1_%d' % ((i,) * 5); n = 'P%dS' % i
        return '\n'.join(['import SN1H.OpsV1'] * (not s.old) + ['import %s_D%d' % (s.name, i), 'namespace %s%s' % (s.ns, n), 'open %s %s%sAnc %sD%d' % (SN1, '' if s.old else 'Smale6AllMasses.SN1H ', s.ns, s.ns, i),
            'theorem chk_struct_%d : checkSmallN1Struct tP tK tKd false tS3h %s cert_%d = true := by decide +kernel' % (i, a, i),
            'theorem chk_pcl_%d : checkSmallN1PairsCl4%s tP tK tKd false tS3h %s bc_%d pairs_%d cl4s_%d smalls_%d = true := by decide +kernel' % (i, '' if s.old else 'H', a, i, i, i, i), 'end %s%s' % (s.ns, n), ''])
    def part(s, i, k, j):
        a = 'sy_%d x0_%d tau1_%d dx_%d dtau1_%d' % ((i,) * 5); n = 'P%d%s%d' % (i, k, j); f, l = ('Simples', 'simples') if k == 'A' else ('ChartBs', 'chartBs')
        return '\n'.join(['import %s_D%d' % (s.name, i), 'namespace %s%s' % (s.ns, n), 'open %s %sAnc %sD%d' % (SN1, s.ns, s.ns, i), 'theorem chk_%s_%d_%d : checkSmallN1%s tP tK tKd false tS3h %s bc_%d %s_%d_%d = true := by decide +kernel' % (k.lower(), i, j, f, a, i, l, i, j), 'end %s%s' % (s.ns, n), ''])
    def closing(s, frame):
        """the closing file; frame: the lines that are the same in all of them (data/closing_file.txt)"""
        f = s.files(); L = ['import Mathlib', 'import C41PfaffSmallN1Slab_v1'] + ['import SN1H.MainV1'] * (not s.old) + ['import %s_%s' % (s.name, n) for n in f[:-1]]; A, B, C = frame
        L += ['', 'namespace %sFinal' % s.ns, *([l.replace(' Smale6AllMasses.SN1H', '') for l in A] if s.old else A), 'open %sAnc' % s.ns, 'open %sPE' % s.ns]
        for i in range(len(s.boxes)): L += ['open %sD%d %sP%dS' % (s.ns, i, s.ns, i)] + ['open %sP%d%s%d' % (s.ns, i, k, j) for k in 'AB' for j in range(s.parts(i, k))]
        L += ['', *B]; s.sid = s.nid = 0; s.done = {}; root = s.node(s.root, L); r = s.root; x, v, d, e = point(whole(r['x'])), point(whole(r['v'])), whole(r['dx']), whole(r['dv'])
        t = '\n'.join(C).replace('SQUARE', s.name[5:]).replace('CENTRE_X', x).replace('CENTRE_V', v).replace('WIDTH_X', str(d)).replace('WIDTH_V', str(e)).replace('ROOT', str(root)); return '\n'.join(L) + '\n' + t
    def tau_lemma(s, n, x, dx, L):
        key = ('box', n['box']) if 'box' in n else id(n)
        if key in s.done: return s.done[key]
        head = 'private lemma tcov_%d : Tau1Covered tP false %s %d %s %d :=\n' ; a = None
        if 'box' in n:
            i = n['box']; e = {}
            for k, w in (('A', 'Simples'), ('B', 'ChartBs')):
                e[k] = 'chk_%s_%d_0' % (k.lower(), i)
                for j in range(1, s.parts(i, k)): e[k] = '(checkSmallN1%s_app %s chk_%s_%d_%d)' % (w, e[k], k.lower(), i, j)
            a = '  tau1Covered_leaf%s chk_struct_%d %s chk_pcl_%d %s' % ('' if s.old else 'H', i, e['A'], i, e['B'])
        else: a = '  tau1Covered_split (by decide) tcov_%d tcov_%d' % (s.tau_lemma(n['L'], x, dx, L), s.tau_lemma(n['R'], x, dx, L))
        k = s.sid; s.sid += 1; s.done[key] = k; L.append(head % (k, x, dx, point(n['t']), n['dt']) + a); return k
    def node(s, n, L):
        x, v, d, e = point(whole(n['x'])), point(whole(n['v'])), whole(n['dx']), whole(n['dv']); num = '(by dsimp only [Pt.val, TTR41CX.T1.dv, tP, p00, p01, p10, p11]; norm_num) '
        if n['kind'] == 'o': a = '  boxCovered_outsideD_R2N1 chk_emp_%d' % n['number']
        elif n['kind'] == 'b': a = '  boxCovered_of_tau1Covered chk_cov_box_%d tcov_%d' % (n['number'], s.tau_lemma(n['tau'], x, d, L))
        else: l = s.node(n['L'], L); r = s.node(n['R'], L); a = '  boxCovered_split%s (by dsimp only [tP]; norm_num) %s%scov_%d cov_%d' % (n['kind'].upper(), num, num, l, r)
        k = s.nid; s.nid += 1; L.append('private lemma cov_%d : BoxCovered tP false true %s %s %d %d true true [] :=\n' % (k, x, v, d, e) + a); return k
