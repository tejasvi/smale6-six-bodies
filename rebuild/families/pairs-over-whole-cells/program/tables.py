"""tables.py: the tables in data/ and the way from a table row back to the full certificates of a pair or group.

One file a block <cell>_<class>_<block>.zst: a line of JSON (head), then byte streams. The head has one entry a pair; its place in every stream is given there, so one pair is read alone.
  small   whole numbers of a certificate as varints: id, box (path of halvings), settings, start of Newton's method, number of corrections, kind and last digits of the member data; then the common boxes
  start   start values of 11 complex unknowns, two or three bytes a number, where no earlier root of the pair serves
  gap     distances between the places of the corrected coefficients;   val   their values (nearly always 1 or -1)
  direct  member data of the direct form (whole numbers), as JSON lines
A head with a mask: every byte of gap and val is stored after an exclusive or with it (plain, these numbers happened to spell words that a search for names and addresses reports)."""
import json, os, subprocess, tempfile
from fractions import Fraction
import members, rows, direct
from taylor import *

HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(os.path.dirname(HERE), 'data'); STREAMS = ('small', 'start', 'gap', 'val', 'direct')

class Reader:
    def __init__(self, b, at): self.b, self.at = b, at
    def byte(self): self.at += 1; return self.b[self.at - 1]
    def u(self):
        n = s = 0
        while True:
            x = self.byte(); n |= (x & 127) << s; s += 7
            if x < 128: return n
    def i(self): n = self.u(); return n >> 1 if n % 2 == 0 else -(n + 1 >> 1)

def halve(box, path):
    """the box after a path of halvings: digits axis, half (0 lower, 1 upper), two a cut"""
    b = list(box)
    for q in range(0, len(path), 2):
        a, z = int(path[q]), int(path[q + 1]); m = (b[2 * a] + b[2 * a + 1]) >> 1; b[2 * a + 1 - z] = m
    return b

def middle(box, S):
    """middle and half width of the box at 2^-S, rounded so that the box is covered"""
    pc = [(box[2 * a] + box[2 * a + 1]) >> (81 - S) for a in range(3)]; u = 80 - S
    return pc, [(max(box[2 * a + 1] - (pc[a] << u), (pc[a] << u) - box[2 * a]) + (1 << u) - 1) >> u for a in range(3)]

def path_of(n):
    """a path of halvings from its number: base 6 digits behind a leading 1"""
    s = ''
    while n > 1: s = '%d%d' % divmod(n % 6, 2) + s; n //= 6
    return s

class Table:
    def __init__(self, block):
        raw = subprocess.run(['zstd', '-dcq', '--long=27', os.path.join(DATA, block + '.zst')], stdout=subprocess.PIPE, check=True).stdout; n = raw.index(b'\n'); self.head = json.loads(raw[:n]); at = n + 1; self.s = {}
        for k in STREAMS: self.s[k] = raw[at:at + self.head['length'][k]]; at += self.head['length'][k]
        if 'mask' in self.head: flip = bytes(x ^ self.head['mask'] for x in range(256)); self.s.update({k: self.s[k].translate(flip) for k in ('gap', 'val')})
        self.pairs = {e['stem']: e for e in self.head['pairs']}

    def pair(self, stem):
        """everything of a pair but the series and the member data"""
        e = self.pairs[stem]; h = self.head; old = e.get('old'); key = stem; stem = stem.split('.')[-1]; w = stem.split('_'); G = {k: e.get(k, h.get(k)) for k in ('family', 'K', 'branch', 'file', 'emitter', 'light', 'named')}; region = w[3][0] == 'r'
        G.update(stem=stem, cell=int(w[0][1:]), cls=int(w[1].strip('k')), sha256=w[-1] + e.get('sha256', ''))
        G['other'] = {j: n for n, v in e.get('other', {}).items() for a, b in v for j in range(a, b + 1)}          # files whose head names another joining file
        if region: G.update(region=w[3][1:].replace('whole', ''), roots=[int(w[4][1:])] + [int(x) for x in w[5:-1]]); G.update(p=len(G['roots']) // 2, tag='%s_%s_%s_g0_%s' % (*w[:3], '_'.join(w[3:-1])), module='GP3F.QRP.' + stem, prefix='GP3F.KG4.' + stem, own='GP3F.KG4.' + stem, named='GP3F.QRP.' + stem)
        elif old:          # only the kernel modules: a group of an older form, or one pair over a whole cell (key KR2.<form>.<stem>)
            pre = key[:-len(stem)]; G.update(old=old, form=e.get('form'), p=e.get('p'), N=e.get('N'), module=None, own='GP3F.%s%s' % (pre or old + '.', stem), named=e.get('named') or 'GP3F.%s%s' % ((pre or old + '.').replace('K', 'Q', 1), stem), tag='_'.join(w[:-1]) if not pre else '%s_k%s_%s' % (w[0], w[1], '_'.join(w[2:-1])))
        else: G.update(p=e['p'], parts=e.get('parts', False), depth=e.get('depth'), cellbox=e.get('cellbox'), tag='_'.join(w[:-1]), module='GP3F.QG5.' + stem, prefix=e.get('prefix', e['own']), own=e['own'])
        R = {k: Reader(self.s[k], x) for k, x in zip(STREAMS, e['at'])}; s = R['small']; base = h['base'] if region else e['base']; root = G.get('region', ''); G['certs'] = []; last = -1
        for _ in range(e['certs']):
            last += 1 + s.u(); code = root + path_of(s.u()); form, S, wd, SX, SY, cfg = h['settings'][s.u()]; c = dict(id=last, code=code, box=halve(base, code), form=form, S=S, W=wd, SX=SX, SY=SY, cfg=cfg); c['pc'], c['h'] = middle(c['box'], S)
            back = s.u()
            if back: c['begin'] = 'P %d' % back
            else:
                q = R['start']; two = q.byte(); v = []
                for _ in range(22):
                    m = q.byte() if two == 2 else q.byte() | q.byte() << 8; m -= (256 if two == 2 else 65536) if m >= (128 if two == 2 else 32768) else 0; x = q.byte(); v += [m, x - 256 if x > 127 else x]
                c['begin'] = 'E ' + ' '.join(map(str, v))
            n = s.u(); at = -1; g, y = R['gap'], R['val']; c['mend'] = []
            for _ in range(n):
                x = g.byte(); at += 1 + (x if x < 255 else g.byte() | g.byte() << 8); z = y.byte(); c['mend'].append((at, (z >> 1 if z % 2 == 0 else -(z + 1 >> 1)) if z < 255 else y.i()))
            f = s.u(); c['direct'] = False
            if f == 63: q = R['direct']; end = q.b.index(b'\n', q.at); c['e'] = json.loads(q.b[q.at:end]); q.at = end + 1; c['direct'] = 'k' in c['e']
            else: kind, two = f & 3, f >> 2 & 1; c['choice'] = [kind, [f >> 3 & 1] + ([f >> 4 & 1] if two else []), [s.i() for _ in range((4 if kind == 0 else 2 if kind == 1 else 0) + 2 * (1 + two))] if f >> 5 else []]
            G['certs'].append(c)
        if 'same' in e: G['leaves'] = [dict(box=c['box'], certs=[c['id']]) for c in G['certs']]
        else:
            ids = [c['id'] for c in G['certs']]; G['leaves'] = []
            for n in range(e.get('boxes', 0)): code = root + path_of(s.u()); G['leaves'].append(dict(box=halve(base, code), certs=[ids[n + s.i()] for _ in range(G['p'])]))
        own = G['own']; per = e.get('per', 12); gone = {j for a, b in e.get('missing', []) for j in range(a, b + 1)}          # certificates a module; numbers of modules that do not exist
        G['modules'] = list(zip(['%s.M%d' % (own, j) for j in range((e['certs'] - 1) // per + 1 + len(gone)) if j not in gone], [G['certs'][j:j + per] for j in range(0, e['certs'], per)]))
        G['owner'] = {c['id']: m for m, cs in G['modules'] for c in cs}
        G['kernel'] = [m for m, _ in G['modules']]          # order of the imports: by number, or by the alphabet
        if e.get('alphabet', not own.startswith('GP3F.KG4.')): G['kernel'].sort()
        return G

def series_program():
    """the compiled series.cpp: PAIR_SERIES names a finished one, else it is built once and kept beside the temporary files of this user"""
    import hashlib
    if os.environ.get('PAIR_SERIES'): return os.environ['PAIR_SERIES']
    src = os.path.join(HERE, 'series.cpp'); d = os.path.join(tempfile.gettempdir(), 'pair-series-%d-%s' % (os.getuid(), hashlib.sha256(open(src, 'rb').read()).hexdigest()[:16])); exe = os.path.join(d, 'series')
    if not os.path.exists(exe):
        os.makedirs(d, mode=0o700, exist_ok=True); t = '%s.%d' % (exe, os.getpid()); subprocess.run([os.environ.get('CXX', 'g++'), '-O2', '-ffp-contract=off', '-std=c++17', '-w', '-o', t, src], check=True); os.replace(t, exe)
    assert os.stat(d).st_uid == os.getuid(), 'another user owns ' + d
    return exe

def fill(G, wanted=None):
    """series, radii and member data of the certificates in the modules of the numbers wanted (all if None)"""
    take = {c['id'] for j, (_, cs) in enumerate(G['modules']) if wanted is None or j in wanted for c in cs}; C = G['certs']; need = {q for q, c in enumerate(C) if c['id'] in take}; lines = []; done = []; place = {}
    for q in range(len(C) - 1, -1, -1):          # the certificates from whose roots the wanted ones start
        if q in need and C[q]['begin'][0] == 'P': need.add(q - int(C[q]['begin'][2:]))
    for n, q in enumerate(sorted(need)):
        c = C[q]; w = c['id'] in take; done += [c] if w else []; place[q] = n; begin = c['begin'] if c['begin'][0] == 'E' else 'P %d' % (n - place[q - int(c['begin'][2:])])
        lines.append(' '.join(map(str, [c['form'], c['S'], c['W'], c['SX'], c['SY']] + c['cfg'] + c['pc'] + c['h'] + [begin, int(w), len(c['mend']) if w else 0])) + (''.join(' %d %d' % x for x in c['mend']) if w else ''))
    out = subprocess.run([series_program(), os.path.join(HERE, 'systems')], input='\n'.join(lines) + '\n', stdout=subprocess.PIPE, text=True, check=True).stdout.split('\n'); assert len(out) == len(done) + 1, 'series: %d answers for %d certificates' % (len(out) - 1, len(done))
    direct.norms(G.get('old') == 'KR2')
    for c, l in zip(done, out):
        w = l.split(); assert w[0] == 'OK' and len(w) == 287, (G['stem'], c['id'], w[0]); q = [list(map(int, x.split(','))) for x in w[1:265]]
        c['X'] = [[q[2 * j], q[2 * j + 1]] for j in range(11)]; c['Y'] = [[q[2 * j], q[2 * j + 1]] for j in range(11, 132)]; c['rad'] = list(map(int, w[265:]))
        if 'e' not in c:
            K, g = environment(c); c['e'] = members.member_data(K, g, c['form'].endswith('S'), c['choice'])
        elif 'Rp' not in c['e']:
            K, g = environment(c); e = c['e']; sp = c['form'].endswith('S'); H = [hull(K, g[j]) for j in (8, 9, 10, 11, 5)]; k = (e['k'][0],) + tuple(map(tuple, e['k'][1:])); V = run(K, g, rows.directX(k) if sp else rows.direct(k)); regs = {n: hull(K, V[r]) for n, r in (rows.DIRECTX if sp else rows.DIRECT)}
            if 'eps' not in e: x = direct.split_eps(K.S, H[4], k); e['eps'] = [x.numerator, x.denominator]
            e['Rp'], e['Rm'] = direct.boxes(K.S, H, regs, k, Fraction(*e['eps']), (e['pmp'], e['pmm']), sp)
