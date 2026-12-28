"""strip_texts.py CODE.so DATA OUT MODULE ..: writes the Lean texts of the named modules TJZL1H.<..>, SLCN.<..>, SLC9.<..> to OUT/<path>.lean.   MODULE may also be   all:<beginning>   for every module whose name begins so.
End: 0 all written, 1 a name is not known, 3 a text does not have its recorded SHA-256 (the compiler changed the order of the operations; the text is not written).

A module TJZL1H.B<..>S<..>, SLCN.C.<..> or SLC9.C.<..> holds one or more certificates.  A certificate: a solution of the six equations of a chart over a small box of three parameters, as power series of degree 5 (X), the inverse
of the Jacobian along it as power series of degree 3 (Y), and radii.
data/certificates/<group>.xz has two lines for a module: a head (JSON: names, program, boxes, SHA-256) and the coded numbers (seven bits a byte, highest bit set).  codec.c computes X and Y anew from the box and
a rough start and corrects them by the coded differences.  All other modules are short and stand as they are in data/short.xz."""
import ctypes, hashlib, json, lzma, os, re, sys
getattr(sys, 'set_int_max_str_digits', lambda n: None)(0)
E, BITS = 2 ** 64, 12                                              # unit of the numbers, bits of a start
OPS = dict(v=0, c=1, a=2, s=3, m=4, n=5, k=6, p=7, d=1)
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


class Chart:
    """the equations of a chart as a straight-line program"""
    def __init__(s, P):
        q = [(t[1], 0, 0, 0) if t[0] in 'vn' else (0, 0, t[1], t[2]) if t[0] == 'c' else (0, 0, t[1] / 2 ** t[3], t[2] / 2 ** t[3]) if t[0] == 'd' else (t[1], 0, t[2], t[3]) if t[0] == 'k' else (t[1], t[2], 0, 0) for t in P['ins']]
        s.P, s.nu = P, len(P['out']); s.a = (len(q), ints([OPS[t[0]] for t in P['ins']]), ints([a[0] for a in q]), ints([a[1] for a in q]), doubles([float(a[2]) for a in q]), doubles([float(a[3]) for a in q]), s.nu, ints(P['out']))


def certificates(chart, head, coded=None, given=None):
    """(X, Y, radii) of the certificates of a module, read from the coded bytes; with given = [(X, Y, radii), ..] it writes the bytes and returns them"""
    c = code.coder_open(coded, len(coded or b'')); old, out, nu = [0] * 32, [], chart.nu; cd, yd = head['degrees'][:2]
    try:
        for n, (pc, h) in enumerate(zip(head['pc'], head['h'])):
            X, Y, rad = given[n] if given else ([0] * (2 * nu * count(cd)), [0] * (2 * nu * nu * count(yd)), [0] * (2 * nu))
            num = lambda ctx, v: (lambda q: (code.coder_number(ctypes.c_void_p(c), ctx, ctypes.byref(q)), q.value)[1])(ctypes.c_int64(v))
            now = [(X[i * count(cd)] + (1 << (63 - BITS))) >> (64 - BITS) for i in range(2 * nu)] if given else None
            start = [old[i] + num(i // 2, now[i] - old[i] if given else 0) for i in range(2 * nu)]; old[:2 * nu] = start
            rR = [num(16 + i, rad[i]) for i in range(nu)]; rI = [rR[i] + num(16 + nu + i, rad[nu + i] - rad[i]) for i in range(nu)]
            x, y = ctypes.create_string_buffer(wide(X), 16 * len(X)), ctypes.create_string_buffer(wide(Y), 16 * len(Y))
            if code.tube(ctypes.c_void_p(c), *chart.a, doubles([v / E for v in pc]), doubles([v / E for v in h]), cd, yd, head['form'], longs(start), BITS, x, y): raise ValueError('certificate %d' % n)
            out.append((narrow(x.raw), narrow(y.raw), rR + rI))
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


# ---- the text
lit = lambda v: str(v) if v >= 0 else '(%d)' % v; items = lambda v: '[' + ', '.join(map(lit, v)) + ']'
WORD = dict(v='.var %d', c='.cst %s %s', d='.cstD %s %s %d', a='.add %d %d', s='.sub %d %d', m='.mul %d %d', n='.neg %d', k='.kmul %d %s %s', p='.pow %d %d')


def instruction(t):
    a = t[1:]
    return WORD[t[0]] % tuple([lit(a[0]), lit(a[1])] + a[2:] if t[0] in 'cd' else [a[0], lit(a[1]), lit(a[2])] if t[0] == 'k' else a)


PLACE = {}


def tensor(d, re_, im_):
    """the coefficients in units of 2^-80 as lists over the powers of the first, second and third letter"""
    if d not in PLACE: PLACE[d] = {m: k for k, m in enumerate((g - i, i - j, j) for g in range(d + 1) for i in range(g + 1) for j in range(i + 1))}
    P = PLACE[d]; pair = lambda k: '(%s, %s)' % (lit(re_[k] << 16), lit(im_[k] << 16))
    return '[' + ', '.join('[' + ', '.join('[' + ', '.join(pair(P[i, j, l]) for l in range(d + 1 - i - j)) + ']' for j in range(d + 1 - i)) + ']' for i in range(d + 1)) + ']'


def text(module, head, T, chart):
    cd, yd, gR, gM = head['degrees']; n5, n3, nu = count(cd), count(yd), chart.nu
    L = ['import MixTMKitLok256V1', 'import MixTMRecGlueV1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
         '/-! # %s %s' % (module, head['top'][0])] + head['top'][1:] + ['', 'namespace ' + module, '', 'open MixTM5 MixTMS MixTMKitsW256 MixHoTM.V0', '', 'noncomputable section', '',
         'noncomputable def prog : List Ins := [' + ', '.join(map(instruction, chart.P['ins'])) + ']', '', 'noncomputable def out : List ℕ := [' + ', '.join(map(str, chart.P['out'])) + ']', '']
    for i, ((X, Y, rad), note, pc, h) in enumerate(zip(T, head['note'], head['pc'], head['h'])):
        x = lambda k: X[k * n5:(k + 1) * n5]; y = lambda k: Y[k * n3:(k + 1) * n3]
        L += ['/-- cert %d: %s -/' % (i, note), 'noncomputable def c%d_pc : List ℤ := %s' % (i, items(pc)), 'noncomputable def c%d_h : List ℤ := %s' % (i, items(h)),
              'noncomputable def c%d_rR : List ℕ := %s' % (i, items(rad[:nu])), 'noncomputable def c%d_rI : List ℕ := %s' % (i, items(rad[nu:])),
              'noncomputable def c%d_X : List (List (List (List (ℤ × ℤ)))) := [%s]' % (i, ', '.join(tensor(cd, x(2 * j), x(2 * j + 1)) for j in range(nu))),
              'noncomputable def c%d_Y : List (List (List (List (List (ℤ × ℤ))))) := [%s]' % (i, ', '.join('[' + ', '.join(tensor(yd, y(2 * (a * nu + b)), y(2 * (a * nu + b) + 1)) for b in range(nu)) + ']' for a in range(nu))),
              'set_option maxHeartbeats 0 in', 'theorem c%d_ok : checkE K%d K%d K%d K%d K%d_lok K%d_lok 3 %d prog out c%d_pc c%d_h c%d_rR c%d_rI (c%d_X.map (encP K%d)) (c%d_Y.map (fun r => r.map (encP K%d))) = true := by decide +kernel' % (
                  i, gR, gM, cd, yd, gR, gM, nu, i, i, i, i, i, cd, i, yd), '']
    return '\n'.join(L + ['end', '', 'end ' + module] + ([''] + ['#print axioms %s.c%d_ok' % (module, i) for i in range(len(T))] if head['print'] else [])) + '\n'


def records(path):
    with lzma.open(path, 'rb') as f:
        while True:
            a = f.readline()
            if not a: return
            head = json.loads(a); b = f.readline()[:-1]; yield head, b


def group(m):
    """the file of a module of certificates"""
    q = re.match(r'(TJZL1H)\.B(\d\d)|(SLCN|SLC9)\.C\.([A-Z]+\d?)', m)
    return q and ('%s.B%s' % (q[1], q[2]) if q[1] else '%s.C.%s' % (q[3], q[4]))


def put(out, module, t):
    p = '%s/%s.lean' % (out, module.replace('.', '/')); os.makedirs(os.path.dirname(p), exist_ok=True)
    q = '%s.%d' % (p, os.getpid())
    with open(q, 'w', encoding='utf-8') as f: f.write(t)
    os.replace(q, p)


def main():
    so, data, out, names = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4:]; exact, begin = {w for w in names if not w.startswith('all:')}, tuple(w[4:] for w in names if w.startswith('all:'))
    want = lambda m: m in exact or bool(begin) and m.startswith(begin); load(so); charts = {k: Chart(P) for k, P in json.load(open(data + '/charts.json')).items()}; n = 0
    for f in sorted(os.listdir(data + '/certificates')):
        g = f[:-3]
        if not any(group(m) == g for m in exact) and not any(g.startswith(b) or b.startswith(g) for b in begin): continue
        for head, coded in records(data + '/certificates/' + f):
            m = head['m']
            if not want(m): continue
            t = text(m, head, certificates(charts[head['program']], head, eight(coded, head['size'])), charts[head['program']])
            if hashlib.sha256(t.encode()).hexdigest() != head['sha256']: print('%s: other numbers than recorded. numbers.c, series.c and codec.c need a compiler that keeps the order of the operations (-ffp-contract=off, no -ffast-math)' % m); return 3
            put(out, m, t); n += 1
    if begin or any(not os.path.exists('%s/%s.lean' % (out, m.replace('.', '/'))) for m in exact):
        with lzma.open(data + '/short.xz', 'rt', encoding='utf-8') as f:
            for l in f:
                m, t = json.loads(l)
                if want(m): put(out, m, t); n += 1
    missing = [m for m in exact if not os.path.exists('%s/%s.lean' % (out, m.replace('.', '/')))]
    print('written', n, *(['no such module:'] + missing[:5] if missing else []), flush=True); return 1 if missing else 0


if __name__ == '__main__': sys.exit(main())
