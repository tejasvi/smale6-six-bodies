"""fast_forms.py NAMES OUT TEXTS LANES [LIBRARY] : for speed only.  The texts of many modules of LinCore, QuaCore and ChartCore (one name a line) through the compiled program fast_forms.cpp,
the same bytes as write_many.py, some hundred times faster.  LIBRARY: the compiled fast_forms.so (without it: beside this file).  PaiCore: write_many.py."""
import ctypes, glob, os, struct, subprocess, sys, multiprocessing as M
D = os.path.dirname(os.path.abspath(__file__)); FAM = {'LinCore': 'L', 'QuaCore': 'Q', 'ChartCore': 'C'}; X = None
IMP = {'L': 'M1LA.LinGenV1', 'Q': 'M1LA.QuaA2V1', 'C': 'M1LA.ChartSepV1'}; END = {'L': 'lin', 'Q': 'qua', 'C': 'in'}
DOC = {'L': '/-! linlib_core_v1 (c116eng1): affine facts of %d certs of %d census modules -/', 'Q': '/-! qualib_core_v1 (c116eng1): quadratic forms of a2 of %d certs of %d census modules -/', 'C': '/-! chartlib_m31_v3 (mlaGen31, gen_chart_mods_v2 api text, grouped): chart-unknown hulls of %d certs of %d census modules -/'}
def install(path):
    global X; sys.path.insert(0, D); import chart_forms as CL; X = ctypes.CDLL(os.path.abspath(path)); X.sections.restype = ctypes.c_void_p; X.sections.argtypes = [ctypes.c_char_p, ctypes.c_long, ctypes.c_char_p, ctypes.c_char_p, ctypes.POINTER(ctypes.c_long)]; X.release.argtypes = [ctypes.c_void_p]
    for i, n in enumerate(('RowsFM1', 'RowsHM1')):
        P, O = CL.rows(n); f = [v for t in P for v in (ord(t[0]),) + tuple(t[1:]) + (0,) * (4 - len(t))]; X.rows(i, len(P), (ctypes.c_int64 * len(f))(*f), (ctypes.c_int32 * 6)(*O))
def section(text, certs, f, name, numbers):
    n = ctypes.c_long(); p = X.sections(text, len(text), certs.encode(), ('%s\t%s\t%s\n' % (f, name, numbers)).encode(), ctypes.byref(n)); b = ctypes.string_at(p, n.value); X.release(p)
    if struct.unpack_from('<q', b)[0] < 0: raise ValueError(b[8:].decode())
    return b[8:]
def span(s): return sum(int(r.split('-')[-1]) - int(r.split('-')[0]) + 1 for r in s.split(','))
def module(f, name, G, texts):
    """the text of a module; G = [(module of the certificates, numbers)]"""
    S = []
    for m, k in G:
        p = next((p for p in (os.path.join(d, m.replace('.', '/') + '.lean') for d in texts.split(':')) if os.path.exists(p)), None)
        if p is None: raise ValueError('the text of this module is needed and not there: ' + m)
        with open(p, 'rb') as t: S.append(section(t.read(), m, f, name, k))
    e = b'\n' if f == 'C' else b''; last = 'c' + G[-1][1].split(',')[-1].split('-')[-1]
    return (''.join('import %s\n' % m for m, _ in G) + 'import %s\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n%s\n\n' % (IMP[f], DOC[f] % (sum(span(k) for _, k in G), len(G)))).encode() + e.join(S) + e + ('#print axioms %s.%s.%s_%s\n' % (name, G[-1][0], last, END[f])).encode()
def one(a):
    f, name, c, out, texts = a; p = os.path.join(out, name.replace('.', '/') + '.lean')
    try: s = module(f, name, [tuple(x.rsplit(':', 1)) for x in c.split(';')], texts)
    except Exception as e: return name, 'FAILED ' + str(e)[:300]
    os.makedirs(os.path.dirname(p) or '.', exist_ok=True); q = '%s.%d.part' % (p, os.getpid()); open(q, 'wb').write(s); os.replace(q, p); return name, 'written'
if __name__ == '__main__':
    names, out, texts, n = sys.argv[1:5]; lib = sys.argv[5] if len(sys.argv) > 5 else os.path.join(D, 'fast_forms.so'); install(lib); want = {l.strip() for l in open(names) if l.strip()}; J = []; k = {}
    for fam, f in FAM.items():
        if not any(w.startswith(fam) for w in want): continue
        for q in glob.glob(os.path.join(D, '..', 'data', fam + '.tsv.zst')):
            p = subprocess.Popen(['zstd', '-dcq', '--long=27', q], stdout=subprocess.PIPE, text=True)
            for l in p.stdout:
                m, c = l.rstrip('\n').split('\t')
                if m in want: J.append((f, m, c, out, texts)); want.discard(m)
            p.wait()
    with M.get_context('fork').Pool(int(n)) as P:
        for m, r in P.imap_unordered(one, J):
            k[r.split(' ')[0]] = k.get(r.split(' ')[0], 0) + 1
            if r[0] == 'F': print(m, r, flush=True)
    print(' '.join('%s %d' % x for x in sorted(k.items())), 'not in the lists', len(want), ' '.join(sorted(want)[:5])); sys.exit(1 if want or 'FAILED' in k else 0)
