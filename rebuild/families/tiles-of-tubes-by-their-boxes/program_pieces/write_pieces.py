"""write_pieces.py MODULE OUT          writes the Lean text of one module to OUT/MODULE.lean
write_pieces.py PIECES OUT [LANES]  writes all 122,245 files, with LANES processes (left out: one for every processor)

  E3UC_<column>_<arm>_<number>    the tests of the tiles that the file E3UD_<column>_<arm> holds, 60 a file
  WE3P_<column>, H2E3KT_<column>  what follows for the whole column; no solution of a certain kind lies in its tiles
  E3F1P<j>_<piece>, E3F1_<piece>  the tests at the faces of a strip in h, four a file, and their sum
  E3FAP<j>_<piece>, E3FA_<piece>  the tests at the faces of a strip in the unknown Y0, four a file, and their sum
  AL2E3XK_<piece>, E3UK<piece>    no solution of a certain kind lies in the strip; its set of the unknowns Y
  E3U_<piece>, E3UH_<piece>, E3UP80_<list>  the piece (strip and column together) and the two forms in which later files use it
The boxes of the tiles come out of data/ of this folder.  data_pieces/ has three small tables, all lengths in units of 2^-36:
  columns.tsv.xz  column | low end and width of its interval of x3 | 1 = it was made with the library module E3UnionKitM5_e3union1 | for some arms the places, in the list of the tests Im and Re of the
                  tube, at which the real part of x3 was tested though the face is not the end of the arm
  pieces.tsv.xz   piece | its column (= : of the same name, - : a strip without a piece) | form: the first digit 0, 4 or 5 says which library module closes the piece (E3UnionKitV2_c25kp, E3UnionKitM4_e3union1,
                  E3UnionKitM5_e3union1), the second digit 1 that the head has one remark more | 1 or 7 = edition of the program that the head of E3UK names, 0 = there is no E3UK | form of E3UH, 0 = there is none |
                  into how many parts E3F1 cuts x2, the real and the imaginary part of h | ends of x2 | ends of x3 | half width of the strip in h
  lists.tsv.xz    list | the program that its head names | one more import | its pieces"""
import json, lzma, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE); sys.path[:0] = [HERE]
import columns, faces, pieces, rest
from links import links
table = lambda f: {l.split('\t', 1)[0]: l.rstrip('\n').split('\t')[1:] for l in lzma.open(os.path.join(ROOT, 'data_pieces', f + '.tsv.xz'), 'rt', encoding='utf-8')}
COLUMNS, PIECES, LISTS, KEPT = table('columns'), table('pieces'), table('lists'), {}
ARMS = 'rp', 'rm', 'ip', 'im', 'iq', 'jq'; LIKE = dict(iq='ip', jq='im')          # iq, jq: a second pair of tubes along the imaginary axis
TESTS = """import E3UD_%s

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

/-! %s (c25kp, e3tube/py/e3tube_emit_v1.py): E3 cross escape tube CHECKS (TE3), column %s, arm %s (one decide +kernel per tile
or face tile; soundness WallTube3.loc3 / faceIm3 / faceIn3 / faceRe3 with WallTubeE3AL2.TE3_good). -/

namespace %s
open HpureE3Zone2 WallE1 WallTube WallTube2 WallTube3 WallTubeE3AL2 E3UD_%s

%s

end %s

"""

def column(c):
    """arm -> tiles T (step, part, x2, h), faces F (x2, h), and the tests of both; the interval of the column"""
    if c in KEPT: return KEPT[c]
    g = 'E3UD_' + re.sub(r'(k\d+[a-z]\d+|x\d+b?)$', '', c)
    if KEPT.get('') != g:                        # the table of one group of columns is kept
        KEPT.clear(); KEPT[''] = g
        with lzma.open(os.path.join(ROOT, 'data', g + '.xz'), 'rt', encoding='utf-8') as f: KEPT['*'] = json.load(f)
    lo, width, _, real = COLUMNS[c]; real = dict(x.split(':') for x in real.split(' ') if x); out = {}
    for a in ARMS:
        D = KEPT['*'].get('E3UD_%s_%s' % (c, a))
        if not D: continue
        T = [(*map(int, t[0][1:].split('_')), tuple(t[1][:2]), list(t[2])) for t in D['T'] if t[0][0] == 'T']; F = [(tuple(t[1][:2]), list(t[2])) for t in D['T'] if t[0][0] == 'F']; LT, LF = links(LIKE.get(a, a), T, F); R = {int(x) for x in real.get(a, '').split(',') if x}
        for i, e in enumerate([e for L in LT + LF for e in L if e[0] != 'In']):
            if i in R: e[0] = 'Re'
        out[a] = T, F, LT, LF
    KEPT[c] = out, int(lo), int(lo) + int(width); return KEPT[c]

def tests(c, a):
    """number of the file -> text of E3UC_<c>_<a>_<number>"""
    X, lo, hi = column(c)
    if a not in X: return {}
    T, F, LT, LF = X[a]; t = c + '_' + a; out = []
    for n, L in [('T%d_%d' % q[:2], L) for q, L in zip(T, LT)] + [('F%d' % i, L) for i, L in enumerate(LF)]:
        own = ' %s V%s' % (n, n.lstrip('T')); s = ['chkVals TE3' + own] + ['chkInZ' + own] * (n[0] == 'T')
        s += ['chkFace%s%s (%s) (%s)' % (k, own, columns.box(x + (0, 0)), columns.box(h)) + {'In': ' ' + to, 'Im': '', 'Re': ' (%d) (%d)' % (lo, hi)}[k] for k, x, h, to in L]; out.append('theorem %s_all : (%s) = true := by decide +kernel' % (n, ' && '.join(s)))
    m = lambda i: 'E3UC_%s_%02d' % (t, i); sign = columns.ARMS[a][0]
    return {i: TESTS % (t, m(i), c, sign, m(i), t, '\n'.join(out[60 * i:60 * i + 60]), m(i)) for i in range((len(out) + 59) // 60)}

def piece(b):
    """the numbers of a piece"""
    c, form, uk, slot, cuts, *v = PIECES[b]; v = [int(x) for x in v]; return b if c == '=' else c, form, uk, int(slot), cuts, tuple(v[0:2]), tuple(v[2:4]), v[4]

def crossing(c, x2, w):
    """the tiles of the column that cross the edge of the strip: (arm, tile, number of its tests, file of tests)"""
    out = []
    for a, (T, F, LT, LF) in column(c)[0].items():
        for i, (k, j, x, h) in enumerate(T):
            lo, hi, edge = {'rp': (h[0], h[1], w), 'rm': (h[0], h[1], -w), 'ip': (h[2], h[3], w), 'im': (h[2], h[3], -w)}[LIKE.get(a, a)]
            if x[0] < x2[1] and x2[0] < x[1] and lo < edge < hi: out.append((a, 'T%d_%d' % (k, j), 2 + len(LT[i]), 'E3UC_%s_%s_%02d' % (c, a, i // 60)))
    return out

node = lambda b: re.sub(r'^(EU|BL|A1U)(c\d+k\d+)([a-z]\d+)$', r'\2_\3', b)
def of_piece(b):
    """name -> text of all files about one piece"""
    c, form, uk, slot, cuts, x2, y, w = piece(b); out = {'AL2E3XK_' + b: rest.strip_kill(b, uk != '0', x2, y, w)}
    if uk != '0': out['E3UK' + b] = pieces.e3uk(b, node(b), 'tools/node_py_v%s.sh' % uk)
    if form == '-': return out
    out.update(faces.f1(b, *map(int, cuts.split(' ')))); out.update(faces.fa(b, 1, 4, 4, 1, 1)); out['E3U_' + b] = pieces.e3u(b, c, 'AL2E3XK_' + b, int(form[0]), x2, y, y, w, crossing(c, x2, w)).replace('%MODE4%', ' (mode-4 strips: `E3UnionKitM4.pieceFacts_union4`)' * int(form[1]))
    if slot: out['E3UH_' + b] = rest.slot(b, slot, x2, y, w)
    return out

def of_column(c, what=('tests', 'column')):
    X, lo, hi = column(c); out = {}
    if 'tests' in what:
        for a in X: out.update(('E3UC_%s_%s_%02d' % (c, a, i), s) for i, s in tests(c, a).items())
    if 'column' in what: out['WE3P_' + c] = columns.column(c, X, lo, hi, COLUMNS[c][2] == '1'); out['H2E3KT_' + c] = columns.kills(c, [(a, 'T%d_%d' % t[:2]) for a in X for t in X[a][0]])
    return out

def a_list(name):
    script, more, L = LISTS[name]; return {'E3UP80_' + name: rest.restated(name, [(b, node(b), node(b).split('_')[0], *piece(b)[5:7]) for b in L.split(' ')], script, more.split())}

def one(m):
    k, _, n = m.partition('_')
    if k == 'E3UC': t, _, i = n.rpartition('_'); c, _, a = t.rpartition('_'); return tests(c, a).get(int(i)) if c in COLUMNS else None
    if k in ('WE3P', 'H2E3KT'): return of_column(n, ('column',))[m] if n in COLUMNS else None
    if k == 'E3UP80': return a_list(n)[m] if n in LISTS else None
    b = m[4:] if m.startswith('E3UK') else n; return of_piece(b).get(m) if b in PIECES else None

def write(m, s, out):
    with open(os.path.join(out, m + '.lean'), 'w', encoding='utf-8', newline='\n') as f: f.write(s)
def job(a):
    kind, names, out = a; n = 0
    for x in names:
        for m, s in {'columns': of_column, 'pieces': of_piece, 'lists': a_list}[kind](x).items(): write(m, s, out); n += 1
    return n

if __name__ == '__main__':
    if len(sys.argv) not in (3, 4): sys.exit(__doc__)
    m, out = sys.argv[1:3]; os.makedirs(out, exist_ok=True)
    if m != 'PIECES':
        s = one(m)
        if s is None: sys.exit('no such module in this folder: ' + m)
        write(m, s, out); sys.exit()
    import multiprocessing
    parts = lambda k, L, n: [(k, L[i:i + n], out) for i in range(0, len(L), n)]; work = parts('columns', sorted(COLUMNS), 8) + parts('pieces', sorted(PIECES, key=lambda b: (piece(b)[0], b)), 16) + [('lists', sorted(LISTS), out)]
    with multiprocessing.Pool(int(sys.argv[3]) if len(sys.argv) == 4 else None) as P: print(sum(P.imap_unordered(job, work)), 'texts written')
