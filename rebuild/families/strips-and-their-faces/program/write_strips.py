"""write_strips.py MODULE OUT      writes the Lean text of one module to OUT/MODULE.lean
write_strips.py ALL OUT [LANES]  writes all 24,689 files, with LANES processes (left out: one for every processor)

  WE3P<piece>                     the strip of a piece and its tests (strips.py)
  E3F1D_<piece>, E3FAD_<piece>    the chains of Newton steps at its faces, in h and in Y0 (faces.py)
  AL2E3KF<piece>..                chains, tests and result for a strip without a column (faces.py)
  AL2E3B.., AL2E3PF.., H2NUL_.., H2NUW_.., H2EUL_.., H2EUW_..    short files that differ in names and numbers only (heads/)
Three tables, one list in a line, all lengths in units of 2^-36:
  data/strips.jsonl.xz  piece | 2 or 4: form of the test | ends of x2 | cuts of x3 | half width of the square of h | box of Y0 | cuts of its real part | boxes of Y1 .. Y5 | one digit for every part of x3: 1 = the part
                        needs no test of the boxes | for every part of x3 and of Y0 five pins (which unknown, centre, bounds) | the boxes with matrix, weights and bounds
  data/faces.jsonl.xz   F1 | piece | its column (= : of the same name) | the tiles of the column at the edge of the strip | cuts of x2, of the real and of the imaginary part of h | for the parts of the faces at the ends of the
                        real part, then of the imaginary part: 0 = the chain ends with the empty box, k = in tile number k | steps of every chain | last digits
                        FA | piece | steps of every chain | last digits
                        KF | piece | tests a file (0 = all in one file) | cuts of x2, of h (two lists), of Y0 (two lists) | steps of every chain | last digits
                        last digits: {chain: {step: {place: difference}}} where a number was first rounded to the other side
  data/small.jsonl.xz   number of the frame in heads/ | beginning of the names | pieces | names that belong to a part of the box of a piece, with the ends of x2 and x3"""
import json, lzma, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE); sys.path[:0] = [HERE]
import faces, strips
from fractions import Fraction
SC, KEPT = 1 << 36, {}

def rows(name):
    with lzma.open(os.path.join(ROOT, 'data', name + '.jsonl.xz'), 'rt', encoding='utf-8') as f: return [json.loads(l) for l in f]
def table(name):
    """strips: piece -> strip; faces: kind + piece -> row; small: module -> (frame, name of the piece or part, own numbers)"""
    if name not in KEPT:
        if name == 'strips': KEPT[name] = {r[0]: r for r in rows(name)}
        if name == 'faces': KEPT[name] = {r[0] + r[1]: r[2:] for r in rows(name)}
        if name == 'small': KEPT[name] = {k + b + 'V1' * k.startswith('AL'): (i, b, v) for i, k, B, own in rows(name) for b, v in [(b, None) for b in B] + list(own.items())}
    return KEPT[name]
def strip(b):
    _, mode, x2, cuts, c, Ku, ucuts, Kc, ex, pins, boxes = table('strips')[b]
    return dict(name='P0', mode=mode, x2B=x2, cuts=cuts, hB=[-c, c, -c, c], Ku=Ku, ucuts=ucuts, Kc=Kc, ex=[e == '1' for e in ex], pins=pins, boxes=boxes)
def even(a, b, n): return [a + (b - a) * i // n for i in range(n + 1)]
def digits(d): return {int(i): {int(j): {int(k): v for k, v in x.items()} for j, x in y.items()} for i, y in d.items()}

def of_faces(key, chains_too=True):
    """all files of one row of the table of faces"""
    k, b = key[:2], key[2:]; r, S = table('faces')[key], strip(b)
    if k == 'F1':
        column, tiles, x2, re_, im, a, c, steps, fix = r; tiles = [(t[:2], t[2:]) for t in tiles.split(' ')] if tiles else []
        return {'E3F1D_' + b: faces.f1d(b, S, b if column == '=' else column, tiles, x2, re_, im, a, c, steps, digits(fix))}
    if k == 'FA': h = S['hB']; u = S['Ku']; return {'E3FAD_' + b: faces.fad(b, S, S['x2B'], even(*h[:2], 4), even(*h[2:], 4), u[:2], u[2:], r[0], digits(r[1]))}
    return faces.kf(b, S, *r[:7], digits(r[7]), None, chains_too)

def of_small(m):
    i, b, own = table('small')[m]; piece = re.sub(r'(C\d+|W|_c\d+_\w+|A\d+)$', '', b) if own or b not in table('strips') else b; S = strip(piece); x = [Fraction(v) for v in own.split(' ')] if own else [Fraction(v, SC) for v in S['x2B'] + [S['cuts'][0], S['cuts'][-1]]]
    v = dict(NAME=m, BOX=b, PIECE=piece, NODE=re.sub(r'^(EU|BL|A1U)(c\d+k\d+)([a-z]\d+)$', r'\2_\3', piece), R=SC // S['hB'][1], C=S['hB'][1])
    for n, q in zip(('X0', 'X1', 'Y0', 'Y1'), x): v['Q' + n], v['S' + n], v['I' + n] = q, '%d / %d' % (q.numerator, q.denominator), int(q * SC)
    if i not in KEPT: KEPT[i] = open(os.path.join(HERE, 'heads', '%02d.txt' % i), encoding='utf-8').read()
    return re.sub('%([A-Z0-9]+)%', lambda q: str(v[q[1]]), KEPT[i])

def one(m):
    if m.startswith('WE3P'): return strips.text(m, [strip(m[4:])]) if m[4:] in table('strips') else None
    for k, name in (('F1', 'E3F1D_'), ('FA', 'E3FAD_'), ('KF', 'AL2E3KF')):
        if m.startswith(name):
            b = m[len(name):]; T = table('faces')
            if k == 'KF' and k + b not in T: b = re.sub(r'(D|P\d+)$', '', b)
            return of_faces(k + b, m.endswith('D')).get(m) if k + b in T else None
    return of_small(m) if m in table('small') else None

def write(m, s, out):
    with open(os.path.join(out, m + '.lean'), 'w', encoding='utf-8', newline='\n') as f: f.write(s)
def job(a):
    kind, names, out = a; n = 0
    for x in names:
        T = of_faces(x) if kind == 'faces' else {x: one(x)}
        for m, s in T.items(): write(m, s, out); n += 1
    return n

if __name__ == '__main__':
    if len(sys.argv) not in (3, 4): sys.exit(__doc__)
    m, out = sys.argv[1:3]; os.makedirs(out, exist_ok=True)
    if m != 'ALL':
        s = one(m)
        if s is None: sys.exit('no such module in this folder: ' + m)
        write(m, s, out); sys.exit()
    import multiprocessing
    parts = lambda k, L, n: [(k, L[i:i + n], out) for i in range(0, len(L), n)]; work = parts('faces', sorted(table('faces')), 4) + parts('strips', ['WE3P' + b for b in sorted(table('strips'))], 50) + parts('small', sorted(table('small')), 200)
    with multiprocessing.Pool(int(sys.argv[3]) if len(sys.argv) == 4 else None) as P: print(sum(P.imap_unordered(job, work)), 'texts written')
