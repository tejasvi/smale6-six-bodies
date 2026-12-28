"""framed_texts.py CODE.so DATA OUT MODULE ..: writes the Lean texts of the named modules to OUT/<path>.lean.   MODULE may also be   all:<beginning>   for every module whose name begins so.
Exit code: 0 all written, 1 a name is not known, 3 a text does not have its recorded SHA-256 (the compiler changed the order of the operations); such a text is not written.

A module holds one or more certificates.  A certificate: a solution of the equations of a chart over a small box of three parameters, as power series (X, one for each unknown), the inverse of the Jacobian along
it as power series (Y), and radii.
data/index.xz names the file of every module; data/texts/<file>.xz has two lines for a module.  The first is a JSON object: m = name, t = the text with a mark in place of every X and Y, d = the degrees of X and Y,
form = the order in which the inverse was computed, chart = the program of the equations when it does not stand in the text, sha256.  The second holds the numbers of X and Y, coded (seven bits a byte, highest bit
set).  codec.c computes X and Y anew from the box and a rough start and corrects them by the coded differences; the box and the equations are read out of the text itself."""
import ctypes, hashlib, json, lzma, os, re, sys
getattr(sys, 'set_int_max_str_digits', lambda n: None)(0)
E, BITS = 2 ** 64, 12                                              # unit of the numbers, bits of a start
MARK = re.compile('^noncomputable def (\\w*)([XY]) : [^\n]* := \x02([LT])$', re.M)      # L: written as lists, T: packed, one number for a series
NAMES = dict(var='v', cst='c', cstD='d', add='a', sub='s', mul='m', neg='n', kmul='k', pow='p'); OPS = dict(v=0, c=1, a=2, s=3, m=4, n=5, k=6, p=7, d=1)
count = lambda d: (d + 1) * (d + 2) * (d + 3) // 6                 # monomials in three letters up to degree d
ints = lambda v: (ctypes.c_int * len(v))(*v); doubles = lambda v: (ctypes.c_double * len(v))(*v); longs = lambda v: (ctypes.c_int64 * len(v))(*v)
wide = lambda v: b''.join(int(a).to_bytes(16, 'little', signed=True) for a in v); narrow = lambda b: [int.from_bytes(b[i:i + 16], 'little', signed=True) for i in range(0, len(b), 16)]


def load(so):
    global code
    code = ctypes.CDLL(so)
    code.coder_open.restype, code.coder_open.argtypes = ctypes.c_void_p, [ctypes.c_char_p, ctypes.c_size_t]
    code.coder_end.restype, code.coder_end.argtypes = ctypes.c_size_t, [ctypes.c_void_p]
    code.coder_bytes.restype, code.coder_bytes.argtypes = ctypes.c_void_p, [ctypes.c_void_p]
    code.coder_free.argtypes = [ctypes.c_void_p]


# ---- the equations of a chart
class Chart:
    """a straight-line program as it stands in a Lean text: the lists of instructions and of the registers of the equations"""
    def __init__(s, prog, out):
        P = []
        for t in re.split(r', (?=\.)', prog): n, *v = t[1:].split(' '); P.append([NAMES[n]] + [int(a.strip('()')) for a in v])
        O = [int(a) for a in out.split(', ')]; s.nu = len(O)
        q = [(t[1], 0, 0, 0) if t[0] in 'vn' else (0, 0, t[1], t[2]) if t[0] == 'c' else (0, 0, t[1] / 2 ** t[3], t[2] / 2 ** t[3]) if t[0] == 'd' else (t[1], 0, t[2], t[3]) if t[0] == 'k' else (t[1], t[2], 0, 0) for t in P]
        s.a = (len(q), ints([OPS[t[0]] for t in P]), ints([a[0] for a in q]), ints([a[1] for a in q]), doubles([float(a[2]) for a in q]), doubles([float(a[3]) for a in q]), s.nu, ints(O))


CHARTS = {}


def chart(frame, name, data):
    """the equations of a module: in its text, or by their name in data/charts.json"""
    m = re.search(r'^noncomputable def prog : List Ins := \[(.*)\]\n\nnoncomputable def out : List ℕ := \[(.*)\]$', frame, re.M)
    key = m.groups() if m else name
    if key not in CHARTS: CHARTS[key] = Chart(*(key if m else json.load(open(data + '/charts.json'))[name]))
    return CHARTS[key]


def boxes(frame):
    """name, middle and half width of the box of every certificate, in the order of the text"""
    num = lambda p, k: [int(a) for a in re.findall(r'-?\d+', re.search(r'^noncomputable def %s%s : [^\n]* := (.*)$' % (p, k), frame, re.M)[1])]
    return [(p, num(p, 'pc'), num(p, 'h')) for p, k, _ in MARK.findall(frame) if k == 'X']


def numbers(C, B, d, form, coded=None, given=None):
    """(X, Y) of the certificates of a module, read from the coded bytes; with given = [(X, Y), ..] it writes the bytes and returns them"""
    c = code.coder_open(coded, len(coded or b'')); old, out, nu = [0] * 64, [], C.nu; cd, yd = d
    try:
        for n, (_, pc, h) in enumerate(B):
            X, Y = given[n] if given else ([0] * (2 * nu * count(cd)), [0] * (2 * nu * nu * count(yd)))
            num = lambda ctx, v: (lambda q: (code.coder_number(ctypes.c_void_p(c), ctx, ctypes.byref(q)), q.value)[1])(ctypes.c_int64(v))
            now = [(X[i * count(cd)] + (1 << (63 - BITS))) >> (64 - BITS) for i in range(2 * nu)] if given else None
            start = [old[i] + num(min(i // 2, 15), now[i] - old[i] if given else 0) for i in range(2 * nu)]; old[:2 * nu] = start
            x, y = ctypes.create_string_buffer(wide(X), 16 * len(X)), ctypes.create_string_buffer(wide(Y), 16 * len(Y))
            if code.tube(ctypes.c_void_p(c), *C.a, doubles([v / E for v in pc]), doubles([v / E for v in h]), cd, yd, form, longs(start), BITS, x, y): raise ValueError('certificate %d' % n)
            out.append((narrow(x.raw), narrow(y.raw)))
        if not given: return out
        n = code.coder_end(ctypes.c_void_p(c))
        if not n: raise MemoryError
        return ctypes.string_at(code.coder_bytes(ctypes.c_void_p(c)), n)
    finally: code.coder_free(ctypes.c_void_p(c))


def seven(b):
    """bytes as groups of seven bits with the highest bit set, so that no byte of the table is a letter by chance; 210 bytes give 240"""
    out = []
    for i in range(0, len(b), 210):
        p = b[i:i + 210]; n = int.from_bytes(p, 'big'); k = (8 * len(p) + 6) // 7
        out.append(bytes([0x80 | n >> 7 * j & 127 for j in range(k - 1, -1, -1)]))
    return b''.join(out)


def eight(t, size):
    out = []
    for i in range(0, size, 210):
        m = min(210, size - i); k = (8 * m + 6) // 7; n = 0
        for x in t[:k]: n = n << 7 | x & 127
        out.append(n.to_bytes(m, 'big')); t = t[k:]
    return b''.join(out)


# ---- a series as it stands in the text: its coefficients in units of 2^-80, in the order of the powers of the first, second and third letter
PLACE = {}
lit = lambda v: str(v) if v >= 0 else '(%d)' % v


def order(d):
    if d not in PLACE:
        P = {m: k for k, m in enumerate((g - i, i - j, j) for g in range(d + 1) for i in range(g + 1) for j in range(i + 1))}
        PLACE[d] = [[[P[i, j, l] for l in range(d + 1 - i - j)] for j in range(d + 1 - i)] for i in range(d + 1)]
    return PLACE[d]


def lists(d, re_, im_):
    return '[' + ', '.join('[' + ', '.join('[' + ', '.join('(%s, %s)' % (lit(re_[k] << 16), lit(im_[k] << 16)) for k in row) + ']' for row in rows) + ']' for rows in order(d)) + ']'


def packed(d, re_, im_):
    f = [2 * v if v >= 0 else 1 - 2 * v for rows in order(d) for row in rows for k in row for v in (re_[k] << 16, im_[k] << 16)]; w = max(1, max(v.bit_length() for v in f))
    return 'H17ZPack.DecV1.decT %d %d %d' % (d, w, sum(v << (w * k) for k, v in enumerate(f)))


def text(frame, T, d):
    """the frame with the numbers in their places"""
    N = iter([v for t in T for v in t]); n5, n3 = count(d[0]), count(d[1]); nu = len(T[0][0]) // (2 * n5) if T else 0
    def fill(m):
        v = next(N); one = dict(L=lists, T=packed)[m[3]]
        if m[2] == 'X': s = '[' + ', '.join(one(d[0], v[2 * j * n5:(2 * j + 1) * n5], v[(2 * j + 1) * n5:(2 * j + 2) * n5]) for j in range(nu)) + ']'
        else: s = '[' + ', '.join('[' + ', '.join(one(d[1], v[2 * j * n3:(2 * j + 1) * n3], v[(2 * j + 1) * n3:(2 * j + 2) * n3]) for j in range(a * nu, a * nu + nu)) + ']' for a in range(nu)) + ']'
        return m[0][:-2] + s
    return MARK.sub(fill, frame)


def records(path):
    with lzma.open(path, 'rb') as f:
        while True:
            a = f.readline()
            if not a: return
            head = json.loads(a); b = f.readline()[:-1]; yield head, b


def put(out, module, t):
    p = '%s/%s.lean' % (out, module.replace('.', '/')); os.makedirs(os.path.dirname(p), exist_ok=True)
    q = '%s.%d' % (p, os.getpid())
    with open(q, 'w', encoding='utf-8') as f: f.write(t)
    os.replace(q, p)


def main():
    so, data, out, names = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4:]; exact, begin = {w for w in names if not w.startswith('all:')}, tuple(w[4:] for w in names if w.startswith('all:'))
    want = lambda m: m in exact or bool(begin) and m.startswith(begin); load(so); done = set()
    with lzma.open(data + '/index.xz', 'rt') as f: files = sorted({g for m, g in (l.split() for l in f) if want(m)})
    for f in files:
        for head, coded in records('%s/texts/%s.xz' % (data, f)):
            m = head['m']
            if not want(m): continue
            t = head['t']; t = text(t, numbers(chart(t, head.get('chart'), data), boxes(t), head['d'], head['form'], eight(coded, head['size'])), head['d'])
            if hashlib.sha256(t.encode()).hexdigest() != head['sha256']: print('%s: other numbers than recorded. numbers.c, series.c and codec.c need a compiler that keeps the order of the operations (-ffp-contract=off, no -ffast-math)' % m); return 3
            put(out, m, t); done.add(m)
    missing = sorted(exact - done)
    print('written', len(done), *(['no such module:'] + missing[:5] if missing else []), flush=True); return 1 if missing or not done else 0


if __name__ == '__main__': sys.exit(main())
