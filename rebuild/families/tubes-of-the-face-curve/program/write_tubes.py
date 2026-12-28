"""write_tubes.py MODULE OUT [DATA] : the Lean text of one module FCF.Box.<chart>.<name> (single tubes of the face curve), OUT/FCF/Box/<chart>/<name>.lean
write_tubes.py --list NAMES OUT LANES [DATA] : many modules, several processes.
DATA (default ../data) holds index.tsv.zst and the tables *.xz. A table is a row of blocks; a block (an xz stream) holds up to some 1,000 tubes of one chart: box, root and radii as whole numbers in the unit 2^-64, and for the centre polynomials X
and the inverse polynomials Y the differences to what tube_numbers computes from box and root, in units of the last binary place of a double. The program adds both and writes the numbers as Lean reads them."""
import sys, os, json, subprocess, lzma, struct, tempfile, hashlib
D = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [D]
import polynomials as T
sys.set_int_max_str_digits(0); KIT = {}; H = {}
TEST = ('A_G2_cj_v3 5 3 11595819062432628736 18642650657500168192 18086456103519911936 21638388834631680 20266198323167232 72057594037927936 -29755978277023125504 8032457113008386048 1514683124799372544 11091345595131615232 -1488224499106833664 11886891537165717504 17958889588575444992 4453979807675198464 -17553171432118372352 -1850029533337331456 6356670185520174080 5222682201228462080',
        'ff8a950bd29f5278a5f768ded848bf649de38dcf2fceefcb82a9e1829091f720')      # one request and the SHA-256 of its answer


def helper():
    """the compiled program tube_numbers, made once for a source and kept in the folder for temporary files"""
    src = D + '/tube_numbers.cpp'; h = hashlib.sha256(open(src, 'rb').read()).hexdigest()[:16]; exe = '%s/tube_numbers_%s_%d' % (tempfile.gettempdir(), h, os.getuid())
    if not os.path.exists(exe): tmp = exe + '.%d' % os.getpid(); subprocess.run([os.environ.get('CXX', 'c++'), '-O2', '-std=c++17', '-ffp-contract=off', '-o', tmp, src], check=True); os.rename(tmp, exe)
    if 'ok' not in H:
        a = subprocess.run([exe, D + '/programs.txt', 'double'], input=TEST[0] + '\n', capture_output=True, text=True).stdout
        if hashlib.sha256(a.encode()).hexdigest() != TEST[1]: raise SystemExit('%s gives other last digits than the tables expect: the compiler has fused or reordered operations; compile tube_numbers.cpp with -O2 -ffp-contract=off and without -ffast-math' % exe)
        H['ok'] = True
    return exe


def ask(rows):
    if 'p' not in H: H['p'] = subprocess.Popen([helper(), D + '/programs.txt', 'double'], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    p = H['p']; o = []
    for r in rows: p.stdin.write(' '.join(map(str, r)) + '\n'); p.stdin.flush(); o.append(list(map(int, p.stdout.readline().split())))
    return o


def last(n):
    """the last binary place of the double n"""
    k = abs(n).bit_length() - 53
    return 1 << k if k > 0 else 1


CODE = bytes(b for b in range(1, 256) if not (65 <= b <= 90 or 97 <= b <= 122 or b in (10, 46, 64)))      # 200 bytes, no letters: the differences 0, 1, -1, 2, -2, .. 99, -99, and last the mark of a larger one
BACK = bytes.maketrans(CODE, bytes(((j + 1) // 2 if j % 2 else -(j // 2)) & 255 for j in range(199)) + b'\x80')


def unpack(b):
    """a block: first line JSON; second line the whole numbers of 16 bytes, hexadecimal, field by field, byte by byte; third line one byte for each difference (CODE); then the larger differences, place and value"""
    h, a, B, e = b.split(b'\n', 3); hd = json.loads(h); n = hd['n']; w = (30 if hd['two'] else 24) * 16; a = bytes.fromhex(a.decode()); t = bytearray(n * w); assert len(a) == n * w and len(B) == n * hd['places']
    for q in range(w): t[q::w] = a[q * n:(q + 1) * n]
    return hd, t, w, B.translate(BACK), dict(map(int, l.split()) for l in e.split(b'\n') if l)


def block(data, at, size):
    if H.get('k') != (data, at):
        with open(data, 'rb') as f: f.seek(at); H['b'] = unpack(lzma.decompress(f.read(size)))
        H['k'] = data, at
    return H['b']


def tubes(data, at, size, first, count):
    """all numbers of the tubes first .. first + count - 1 of a block"""
    hd, t, w, B, E = block(data, at, size); n, P = hd['n'], hd['places']; gR, gM, cd, yd = hd['cfg']; A = [[int.from_bytes(t[i * w + 16 * j:i * w + 16 * j + 16], 'little', signed=True) for j in range(w // 16)] for i in range(first, first + count)]
    NX = (cd + 1) * (cd + 2) * (cd + 3) // 6; NY = (yd + 1) * (yd + 2) * (yd + 3) // 6; out = []
    for i, (a, m) in enumerate(zip(A, ask([[hd['chart'], cd, yd] + a[:6] + a[-12:] for a in A]))):
        v = []
        for j in range(P):
            q = B[j * n + first + i]; q = E[j * n + first + i] if q == 128 else q - 256 if q > 128 else q; v.append(m[j] + q * last(m[j]))
        X = [(v[2 * NX * u:2 * NX * u + NX], v[2 * NX * u + NX:2 * NX * (u + 1)]) for u in range(6)]; o = 12 * NX; Y = [[(v[o + 2 * NY * (6 * r + s):o + 2 * NY * (6 * r + s) + NY], v[o + 2 * NY * (6 * r + s) + NY:o + 2 * NY * (6 * r + s + 1)]) for s in range(6)] for r in range(6)]
        out.append(dict(pc=a[:3], h=a[3:6], rR=a[6:12], rI=a[12:18] if hd['two'] else a[6:12], X=X, Y=Y, cdeg=cd, ydeg=yd, gR=gR, gM=gM))
    return out


def kit(g):
    if g not in KIT: KIT[g] = (T.mk_kit(g, 64, 160), T.monos(g))
    return KIT[g]


def pack(g, cs):
    K, mons = kit(g); assert len(cs) == len(mons); v = 0
    for c, t in zip(cs, mons): v += c << (K.L.w * T.pexp(K.L, t))
    return T.mkTM(K, v, 0)


def text(module, cover, certs):
    _, _, TAG, MOD = module.split('.'); ilit = lambda v: str(v) if v >= 0 else '(%d)' % v; pmlit = lambda p: '⟨%s, %d, %d⟩' % (ilit(p.v), p.e, p.bd); ctlit = lambda g, x: '(%s, %s)' % (pmlit(pack(g, x[0])), pmlit(pack(g, x[1]))); lst = lambda f, v: '[' + ', '.join(f(q) for q in v) + ']'
    L = ['import MixTMKitLok160V1', 'import MixTMCheckV1', 'import WCDF1.SEAM.ProgK1%sV1' % TAG, '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option Elab.async false', '',
         '/-! single tubes of the face curve of the core, cover %s: certificates of a2fCert1 (2026-12-23) as they passed the exact twin, written by a2fc_gen_light_v2.py; index %s__index.json -/' % (cover, MOD), '', 'namespace %s' % module, '', 'open MixTM5 MixTMC6 MixTMS MixTMKits5', '']
    for n, c in enumerate(certs):
        nm = 'c%d' % n; gR, gM, cd, yd = c['gR'], c['gM'], c['cdeg'], c['ydeg']
        L += ['noncomputable def %s_pc : List Int := ' % nm + lst(ilit, c['pc']), 'noncomputable def %s_h : List Int := ' % nm + lst(ilit, c['h']), 'noncomputable def %s_rR : List Nat := ' % nm + lst(str, c['rR']), 'noncomputable def %s_rI : List Nat := ' % nm + lst(str, c['rI']),
              'noncomputable def %s_X : List CT := ' % nm + lst(lambda x: ctlit(cd, x), c['X']), 'noncomputable def %s_Y : List (List CT) := ' % nm + lst(lambda r: lst(lambda y: ctlit(yd, y), r), c['Y'])]
        L += ['set_option maxHeartbeats 0 in', 'theorem %s_ok : checkE K%d K%d K%d K%d K%d_lok K%d_lok 3 6 WCDF1.SEAM.K1.%s.prog WCDF1.SEAM.K1.%s.out %s_pc %s_h %s_rR %s_rI %s_X %s_Y = true := by decide +kernel' % ((nm, gR, gM, cd, yd, gR, gM, TAG, TAG) + (nm,) * 6), '']
    return '\n'.join(L + ['end %s' % module, ''] + ['#print axioms %s.c%d_ok' % (module, i) for i in range(len(certs))] + [''])


def index(data, want):
    R = []; p = subprocess.Popen(['zstd', '-dcqf', data + '/index.tsv.zst'], stdout=subprocess.PIPE, text=True)
    for l in p.stdout:
        q = l.rstrip('\n').split('\t')
        if q[0] in want: R.append((q[0], data + '/' + q[1], int(q[2]), int(q[3]), int(q[4]), int(q[5]), q[6])); want.discard(q[0])
    p.wait(); return R


def one(a):
    (m, f, at, size, first, count, cover), out = a; p = os.path.join(out, m.replace('.', '/') + '.lean'); s = text(m, cover, tubes(f, at, size, first, count)); os.makedirs(os.path.dirname(p), exist_ok=True); open(p + '.part', 'w').write(s); os.rename(p + '.part', p); return m


if __name__ == '__main__':
    a = sys.argv[1:]; many = a[0] == '--list'; a = a[1:] if many else a; data = os.path.abspath(a[3] if many and len(a) > 3 else a[2] if not many and len(a) > 2 else D + '/../data'); want = {l.split('\t')[0].strip() for l in open(a[0]) if l.strip()} if many else {a[0]}; R = index(data, want); helper()
    if want: print('not in the tables:', len(want), ' '.join(sorted(want)[:5]), file=sys.stderr)
    if many:
        import multiprocessing as M
        R.sort(key=lambda r: r[1:5])
        with M.get_context('fork').Pool(int(a[2])) as P: n = sum(1 for _ in P.imap_unordered(one, [(r, a[1]) for r in R], chunksize=8))
        print('written', n)
    else: [one((r, a[1])) for r in R]
    raise SystemExit(3 if want else 0)
