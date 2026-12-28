"""make.py LIBRARY OUT MODULE ..: writes the Lean texts of the modules to OUT/<path>.lean.   MODULE may be  all:<beginning>  for every module whose name begins so.   make.py --list : the names of all modules
data/<group>.xz: a line for every module of a group (one zero in one chart over one part of the band): its name, its text with  @  in place of the long numbers of its cells, and for every cell the kind of digits and the start point (twenty doubles)
data/short.xz: the modules without cells, as they are.
End: 0 all written, 1 a name is not known, 3 the compiler changed the order of the operations (nothing is written then)."""
import json, lzma, os, re, struct, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE]; DATA = HERE + '/../data/'
TRIAL = 'a23c75908029784418f570539e343f6c331c47fd832e4bf231916055f84dc869'
BOX = re.compile(r'noncomputable def D : Cell := ⟨K\d+, (\d+), ts(\d), tsY, fun b => \[([^\]]*)\]\.getD b 0, fun b => \[([^\]]*)\]\.getD b 0,')
ints = lambda s: [int(x.strip().strip('()')) for x in s.split(',')]
def lines(name):
    with lzma.open(DATA + name, 'rt', encoding='utf-8') as f:
        for l in f: yield json.loads(l)
def group(m): g = re.match(r'G1LZ\.([ZO]\d+[A-Za-z0-9]*?)c\d+$', m); return g and g[1]
def fill(text, chart, cells, memo={}):
    """the text with the long numbers of its cells"""
    import cells as K; parts = text.split('@'); out = [parts[0]]
    for i, (kind, start) in enumerate(cells):
        w, D, c, h = BOX.search(parts[2 * i + 2]).groups(); k = chart, kind, int(D)
        if k not in memo: memo[k] = K.Chart(*k)
        X, Y = memo[k].numbers(ints(c), ints(h), struct.unpack('<20d', bytes.fromhex(start))); out += [K.centre_text(X, int(w)), parts[2 * i + 1], K.inverse_text(Y, int(w), 24), parts[2 * i + 2]]
    return ''.join(out)
def write(out, m, s):
    p = '%s/%s.lean' % (out, m.replace('.', '/')); os.makedirs(os.path.dirname(p), exist_ok=True)
    q = '%s.part%d' % (p, os.getpid())
    with open(q, 'w', encoding='utf-8', newline='\n') as f: f.write(s)
    os.replace(q, p)
def main(library, out, names):
    import cells as K; K.load(library, DATA + 'matrices.xz')
    if K.trial() != TRIAL: print('the compiler changed the order of the operations: the last digits would be others', file=sys.stderr); return 3
    files = sorted(f for f in os.listdir(DATA) if f.endswith('.xz') and f != 'matrices.xz'); left = set(names); beginnings = tuple(n[4:] for n in names if n.startswith('all:'))
    for f in files:
        want = [n for n in names if not n.startswith('all:')]; g = f[:-3]
        if g != 'short' and not beginnings and not any(n.startswith('G1LZ.' + g) for n in want): continue
        for row in lines(f):
            if row[0] in left or beginnings and row[0].startswith(beginnings): write(out, row[0], fill(*row[1:]) if len(row) > 2 else row[1]); left.discard(row[0]); left -= {'all:' + b for b in beginnings if row[0].startswith(b)}
    for n in sorted(left): print('not a module of this folder: ' + n, file=sys.stderr)
    return 1 if left else 0


if __name__ == '__main__':
    a = sys.argv[1:]
    if a == ['--list']:
        for f in sorted(os.listdir(DATA)):
            if f.endswith('.xz') and f != 'matrices.xz': print('\n'.join(r[0] for r in lines(f)))
    elif len(a) >= 3: sys.exit(main(a[0], a[1], a[2:]))
    else: raise SystemExit(__doc__)
