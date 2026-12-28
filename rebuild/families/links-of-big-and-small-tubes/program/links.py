"""links.py MODULE OUT: writes the Lean text of a file of the package P55XI into OUT.

data/ holds the text with a hole for every record RecD of a tube: @N<name> or @R<name>. A record is made of the box of the tube (centre, half widths), its radii and the digits of its
centre polynomials: one long number for each polynomial, with a fixed width for every coefficient. All of it follows from the text of the tube itself (packages P55L and P55N), which must
stand in OUT. @N: the record names the lists of the tube, @R: it writes them out, @D<n>: only the digits are missing (the radii are larger ones of the file itself)."""
import sys, os, re, zlib, subprocess
H = os.path.dirname(os.path.abspath(__file__)); D = H + '/../data/'
TS = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)] + [(a, b, d - a - b) for d in range(2, 7) for a in range(d, -1, -1) for b in range(d - a, -1, -1)]   # the monomials of degree at most 6 in the order of the digits
SLOT = {t: t[0] + 51 * t[1] + 71 * t[2] for t in TS}; ORDER = sorted(TS, key=SLOT.get); AT = [ORDER.index(t) for t in TS]                              # place of each monomial in the packed number of the tube, 72 bits a coefficient
OF = re.compile(r'recOK K9 K6 ts6 (\S+)\.(r\d+)_nw\.1 (\S+) = true')
def line(text, r, n): m = re.search(r'(?m)^(?:noncomputable )?def %s_%s : [^\n]*? := ([^\n]*)$' % (r, n), text); return m and m[1]
def packed(X, sx):
    """coefficients out of the packed numbers Xd, 72 bits each, shifted by sx"""
    m = (1 << 72) - 1; return [[(((n >> (72 * i)) & m) - (1 << 71)) << sx for i in AT] for p in X for n in p]
def start():
    """the arithmetic of the Newton steps; its products compiled, when there is a C compiler (the same whole numbers without it, much slower)"""
    global T, CC, KS, ES, EQ
    sys.path.insert(0, H + '/newton'); import mixtm4_twin_v1 as T, mixcore_twin_v4 as CC, json, tempfile, shutil
    so = 'tmfast_core_v2.so'; w = None
    try:
        if not os.path.exists(H + '/newton/' + so):
            cc = shutil.which('cc') or shutil.which('gcc') or shutil.which('clang'); w = tempfile.mkdtemp()
            for f in ('tmfast_v2.py', 'tmfast_v2.c'): shutil.copy(H + '/newton/' + f, w)
            if cc and subprocess.run([cc, '-O3', '-shared', '-fPIC', '-o', w + '/' + so, w + '/tmfast_v2.c'], stderr=subprocess.DEVNULL).returncode == 0: sys.path.insert(0, w)
        if os.path.exists((w or H + '/newton') + '/' + so): import tmfast_v2; tmfast_v2.on(T)
    except OSError: pass
    if w: shutil.rmtree(w, ignore_errors=True)
    KS = [T.mk_kit(g, 64, 192) for g in range(10)]; ES = [T.pexp(KS[6].L, t) for t in TS]; EQ = json.load(open(D + 'equations.json'))
def computed(text, r):
    """long form of a tube: the text gives only the start and lets Lean compute the polynomials by Newton steps; the same steps here"""
    if 'KS' not in globals(): start()
    z = lambda n: [int(x) for x in re.findall(r'-?\d+', line(text, r, n))]; two = lambda v: [(v[i], v[i + 1]) for i in range(0, len(v), 2)]; nu, k = re.match(r'newton Ks 3 (\d+) 6 3 .* prog(\w+) out\w+$', line(text, r, 'nw')).groups(); nu = int(nu); y = two(z('y0')); e = EQ[k]
    X, _ = CC.newton(KS, 3, nu, 6, 3, z('pc'), z('h'), two(z('x0')), [y[i * nu:(i + 1) * nu] for i in range(nu)], [tuple(q) for q in e['prog']], e['out']); o = T.oin(KS[6]); m = (1 << 192) - 1
    return [[(((q.v + o) >> (192 * i)) & m) - (1 << 191) for i in ES] for a in X for q in (a[0], a[1])]
def polynomials(text, r):
    """width and digits of the centre polynomials of the box r of a tube file, as they stand in a record"""
    x = line(text, r, 'Xd'); L = packed([(int(a, 16), int(b, 16)) for a, b in re.findall(r'\(0x([0-9a-f]+), 0x([0-9a-f]+)\)', x)], int(re.match(r'nw63e? (\d+)', line(text, r, 'nw'))[1])) if x else computed(text, r)
    w = max(2, max(abs(c).bit_length() for v in L for c in v) + 1); w = (w + 7) // 8 * 8; R = [sum((2 * abs(c) + (c < 0)) << (w * i) for i, c in enumerate(v)) for v in L]; return '%d, [%s]⟩' % (w, ', '.join('(%d, %d)' % (R[2 * j], R[2 * j + 1]) for j in range(len(R) // 2)))
def record(text, t, r, named): return '⟨%s, %s' % (', '.join('%s.%s_%s' % (t, r, n) if named else line(text, r, n) for n in ('pc', 'h', 'rR', 'rI')), polynomials(text, r))
def tubes(s): return sorted({a[0] for a in OF.findall(s)})
def fill(s, read):
    """s: the text with holes; read: name of a tube file -> its text"""
    of = {n: (t, r) for t, r, n in OF.findall(s)}; T = {}
    def tube(n):
        t, r = of[n]
        if t not in T: T[t] = read(t)
        return T[t], t, r
    s = re.sub(r'(?m)^@([NR])(\S+)$', lambda m: 'noncomputable def %s : RecD := %s' % (m[2], record(*tube(m[2]), m[1] == 'N')), s)
    return re.sub(r'(?m)^(noncomputable def (\S+) : RecD := ⟨.*, )\d+, @D\d+⟩$', lambda m: m[1] + polynomials(tube(m[2])[0], tube(m[2])[2]), s)
def shortened(M):
    """the text of M with holes, out of its portion of data/"""
    p = subprocess.Popen(['zstd', '-dcq', '--long=27', '%s%02d.zst' % (D, zlib.crc32(M.split('.')[1].encode()) % 64)], stdout=subprocess.PIPE); h = b'=' + M.encode() + b'\t'
    while True:
        l = p.stdout.readline()
        if not l: sys.exit('no such file: ' + M)
        x = p.stdout.read(int(l.split(b'\t')[1]))
        if l.startswith(h): p.kill(); p.wait(); return x.decode()
def main(M, OUT):
    s = shortened(M); path = lambda n: OUT + '/' + n.replace('.', '/') + '.lean'
    def place(n):
        """the text of a tube: in OUT, or, for the two files in samples/, in data/example"""
        return next((p for p in (path(n), D + 'example/' + n.replace('.', '/') + '.lean') if os.path.exists(p)), None)
    miss = [t for t in tubes(s) if not place(t)]
    if miss: sys.exit('these texts have to stand in %s first:\n%s' % (OUT, '\n'.join(miss)))
    t = fill(s, lambda n: open(place(n), encoding='utf-8').read()); os.makedirs(os.path.dirname(path(M)), exist_ok=True); q = '%s.part%d' % (path(M), os.getpid())
    with open(q, 'w', encoding='utf-8') as h: h.write(t)
    os.replace(q, path(M))
if __name__ == '__main__': main(*sys.argv[1:3])
