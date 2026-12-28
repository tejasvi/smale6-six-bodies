"""write_near.py MODULE OUT : writes the Lean text of one module of the family MF2NS to OUT/<path>.lean, byte for byte as it was compiled.
write_near.py --sums SIDE FROM STEP SETTING SUMS : writes every STEP-th file of a side in memory and compares its SHA-256 with a list "module TAB sum" (a test of the whole family)."""
import sys, os, json, re, hashlib, time
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); sys.path.insert(0, HERE); sys.dont_write_bytecode = True
import shape
from fractions import Fraction as Fr
WIDE = dict(OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', OPENBLAS_CORETYPE='SkylakeX'); NARROW = dict(WIDE, OPENBLAS_CORETYPE='Haswell', NPY_DISABLE_CPU_FEATURES='X86_V4 AVX512_ICL AVX512_SPR')     # the two kinds of processor on which the pieces were computed


def side(name):
    v = json.load(open(os.path.join(DATA, 'sides.json')))[name]; v['regs'] = [(Fr(a), Fr(b), {tuple(int(x) for x in k.split(',')): Fr(c) for k, c in f.items()}) for a, b, f in v['regs']]; v['roots'] = [None if r is None else [Fr(x) for x in r] for r in v['roots']]; return v
def table(name): return [l.rstrip('\n').split('\t') for l in open(os.path.join(DATA, 'trees', name + '.tsv'))]


FAST = r'^import (?:MF2N\.FastCV[123]|C5Q0\.FastQV[12])\n'
def library(t, way):
    """the same proofs over the library file of the fast tests with which the file was compiled in the end: p = as written; m = KGF6.FastM1; q = C5Q0.FastQV2; n = KGF6.FastM2 and v = PKNS.FastV4,
    whose tests and closing lemmas have names of their own (n: for the plain pieces only, v: for all)"""
    if way == 'p': return t
    if way == 'm' and 'import C0N.FastV1\n' in t: return t.replace('import MF2N.FastCV2\nimport C0N.FastV1\n', 'import KGF6.FastN1\n', 1)
    if not re.search(FAST, t, re.M): return t
    names = [('MF2N.leaf_pieceV', 'PKNS.leaf_pieceKV'), ('MF2N.leaf_pieceU', 'PKNS.leaf_pieceKU')] * (way in 'nv') + [('C5Q0.leaf_pieceQ', 'PKNS.leaf_pieceKQ'), ('MF2N.leaf_pieceQU', 'PKNS.leaf_pieceKQU')] * (way == 'v')
    for x, y in [('PKNS.tstP', 'PKNS.tstQ')] * (way in 'nv') + [('C5Q0.KV.test', 'PKNS.tstV')] * (way == 'v'): t = re.sub(r'^(theorem [uv]\w* : )%s (.* = true := by fastk)$' % re.escape(x), r'\1%s \2' % y, t, flags=re.M)
    for x, y in names: t = re.sub(r'(?<![\w.])%s (?=\()' % re.escape(x), y + ' ', t)
    m = re.search(FAST, t, re.M); return t[:m.start()] + 'import %s\n' % dict(v='PKNS.FastV4', m='KGF6.FastM1', n='KGF6.FastM2', q='C5Q0.FastQV2')[way] + re.sub(FAST, '', t[m.start():], flags=re.M)


def whole(t, way, more=()):
    """the text over its library file, with the import line that ten files got when they were compiled again"""
    t = library(t, way); return t.replace('\n\nset_option', '\nimport %s\n\nset_option' % more[0], 1) if more else t


def part_text(S, G, m, root, word):
    """one file M<n>: the pieces of a subtree and the nodes above them; G = the arithmetic (names of pieces.py), started for this tube"""
    zero = S.get('writer'); again = word.endswith('+'); lv, cuts = shape.leaves(root, word.rstrip('+'), 2 if zero else 1); txt, names, T = {}, {}, []; mod = 'MF2NS.' + S['name']; nm = shape.nm
    for q, c in lv:
        if zero: c, k = 'o', c
        how = ['out', 'out'] if c == 'o' else ['FS', 'FS'] if c == 'f' else ['XS' if c in 'xz' else 'S', 'XS' if c in 'yz' else 'S']
        if zero: how = [('X' if x.isupper() else '') + KIND[x.lower()] for x in k]
        _, t, why = G['leaf']((q, tuple(str(x) for x in shape.box(S['roots'], q)), how, S['side']))
        if t is None: raise ValueError('%s: %s' % (q, why))
        txt[q] = t; names[q] = ('P' + nm(q), 'l' + nm(q))
    def rec(q):
        if q not in cuts: T.append(txt[q]); return
        rec(q + '%d0' % cuts[q]); rec(q + '%d1' % cuts[q]); T.append(shape.node(S, q, cuts[q], names)); names[q] = ('P' + nm(q), 'n' + nm(q))
    rec(root); Tn, sd = 'KGNS.T.' + S['tube'], shape.tf(S['side'] == 'B')
    if again: T.append('/-- the name of the earlier print -/\ntheorem l%s (G : ℝ → ℝ → ℝ → Prop) (hG : ∀ p0 p1 p2, G p0 p1 p2 → 0 < p2) : RLF1.LeafCloseDXrG 0 (MF2N.zsC %s.T %s G %s P%s) (DBSWP.k0 .mix%d) := n%s G hG\n' % (nm(root), Tn, sd, shape.rg(root), nm(root), S['cls'], nm(root)))
    if zero: new = any(z in x for x in T for z in ('C0N.', 'C3NS.', 'D0NS.')); lib = 'MF2N.FastCV%d%s' % (3 if any('.okU ' in x for x in T) else 2, '\nimport C0N.FastV1' if new else '') if zero == 'cvw0' else dict(cvw5='C0N.FastSb', cvw6='C0N.FastSc', cvs2='C3NS.FastSV4', cvs3='D0NS.FastV2')[zero] if new else 'KGF6.FastM1'
    else: lib = 'MF2N.FastCV%d%s' % (3 if any('.okU ' in x for x in T) else 2, ''.join('\nimport ' + i for i, w in (('C5Q0.FastQV1', 'C5Q0.'), ('MF2N.PieceCV4', 'leaf_pieceQU')) if any(w in x for x in T)))
    return 'import %s.Phi\nimport PKNS.T.%s\nimport %s\n%s\n/-! # %s.%s (%s): subtree %s of side %s of the pair box %s, %d leaves, every outer mass -/\n\nnamespace %s.%s\nopen %s\n\n%s\nend %s.%s\n' % (
        mod, S['tube'], lib, shape.HEAD, mod, m, shape.STORED[S.get('writer', 'cvw0') != 'cvw0'], root, S['side'], S['tube'], len(txt), mod, m, mod, '\n'.join(T), mod, m)


KIND = dict(o='out', a='S', s='s', d='D', r='R', w='W', v='w', l='V', z='SL', f='FS', e='Fs')           # class 0: what closes a member (small letter; capital = without the cube root of t): a the plain sign or a label, s the sharp sign, d / r the leading order, w windows, v / l sign and label of the widened member, z a literal of its own; ff, ee = one disc for both


def arithmetic0(S):
    """class 0: the writers of the folder zero, loaded in its own order; the two sides of cvw5 were written before the word P existed"""
    Z = os.path.join(HERE, 'zero'); sys.path[:0] = [Z, os.path.join(HERE, 'twin')]; import near_home; near_home.Home.first = os.path.join(Z, 'pair'); os.environ['WORDS'] = '0'; os.environ['WORDP'] = '0' if S['writer'] == 'cvw5' else '1'; a = sys.argv; sys.argv = ['x', 't', S['tube'], S['side'], '/nowhere', '1']
    f = os.path.join(Z, S['writer'] + '.py'); W = {'__name__': 'writer', '__file__': f}; exec(compile(open(f).read(), S['writer'], 'exec'), W); sys.argv = a; G = W['G2']; G['init'](S['tube']); G['REGS'][:] = S['regs']
    if S['writer'] == 'cvs2':
        for l in open(os.path.join(DATA, 'literals', S['name'] + '.tsv')): k, far, v = l.rstrip('\n').split('\t'); v = [int(x) for x in v.split(' ')]; W['SLIT'][k] = dict(far=far, Y0=v[0:2], n0=v[2:4], n1=v[4:6], n2=v[6:8], nb=v[8:10], mu=v[10])
    return G


def arithmetic(S):
    if S.get('writer'): return arithmetic0(S)
    G = {'__name__': 'pieces', '__file__': os.path.join(HERE, 'pieces.py')}; exec(compile(open(G['__file__']).read(), 'pieces.py', 'exec'), G); G['start'](S['tube'], S['regs'])
    if None in S['roots']: r = G['roots'](); S['roots'] = [list(b) if a is None else a for a, b in zip(S['roots'], r)]
    return G


def sums():
    name, a, k, setting, f = sys.argv[2:7]; S = side(name); W = dict(l.rstrip('\n').split('\t') for l in open(f)); T = table(name)[int(a)::int(k)]; G = arithmetic(S); sha = lambda t: hashlib.sha256(t.encode()).hexdigest()
    for r in T:
        t0 = time.time(); w = W['MF2NS.%s.%s' % (name, r[0])]
        try: t = part_text(S, G, r[0], r[1], r[2]); x = next((c for c in ([r[3][0]] if len(r) > 3 and r[3] else []) + list('pvmnq') if sha(whole(t, c, r[4:])) == w), 'OTHER')
        except (ValueError, AssertionError) as e: x = 'FAULT ' + str(e)[:90]
        print('%s\t%s\t%s\t%s\t%d\t%.2f' % (name, r[0], setting, x, sum(c not in '012+' for c in r[2]), time.time() - t0), flush=True)


def main():
    if sys.argv[1] == '--sums': return sums()
    module, out = sys.argv[1:3]; fam, name, last = module.split('.'); S = side(name)
    if last == 'Phi': t = shape.phi_text(S)
    elif last == 'Side': t = shape.side_text(S, [(r[0], r[1], r[2]) for r in table(name)])
    else:
        r = next(r for r in table(name) if r[0] == last); E = NARROW if r[3][1] == '2' else WIDE
        if os.environ.get('NEAR_SET') != r[3][1]: os.execve(sys.executable, [sys.executable, '-B', os.path.abspath(__file__), module, out], dict(os.environ, NEAR_SET=r[3][1], **E))
        t = whole(part_text(S, arithmetic(S), last, r[1], r[2]), r[3][0], r[4:])
    f = os.path.join(out, *module.split('.')) + '.lean'; os.makedirs(os.path.dirname(f), exist_ok=True); open(f, 'w').write(t)


if __name__ == '__main__': main()
