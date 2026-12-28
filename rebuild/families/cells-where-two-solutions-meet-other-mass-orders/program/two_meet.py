"""two_meet.py MODULE OUT              writes the Lean text of MODULE (F2FBH2..) below OUT
two_meet.py all OUT [PART PARTS]     every text of the table, or one of PARTS equal shares

A data file F2FBH2.CL.<cell>.<mx2 or mx3>.<chart>_f<n> holds certificates for two solutions that come close to each other or meet, over boxes in three parameters, and what follows from them on smaller boxes. data/frames holds
the texts with marks. In front of a data file stand four lines:
  @form 0|1       the kind of processor on which it was made (certificates.py), one figure for all certificates or one for each
  @box ..         centre and half widths of the box of every certificate, whole numbers at 2^-80
  @start ..       a start for the 22 real numbers of the solution, whole numbers at 2^-8
  @radii ..       22 radii a certificate, each as m.e with r = m 2^e + 1, m in hexadecimal digits
@Ps stands for the packed certificates (certificates.py), @Pr a b, @RMs a b and @Pd a b (or @Pr_3 a b ..) for the entries a, .., b - 1 of the lists of the smaller boxes (leaves.py), @W, @Wr and @Wd for their widths in bits. In the files of checks, @K a b and @S a b stand for the
lines of the certificates or boxes a, .., b - 1. A text is written only when the first 16 digits of its SHA-256 are those of the table."""
import sys, os, re, subprocess, hashlib
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, '..', 'data'); sys.dont_write_bytecode = True; sys.path.insert(0, HERE)
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
import certificates as C, leaves as L
K = 'theorem k%d : (cpOf %d).kcheckT = true := RK1.F3KT.kcheckT_of_kcheckT3D _ (by decide +kernel)'
S = 'theorem s%d : subBoolCC (cpOf %d) (cfOf %d) (cbOf %d) R R (rmOf %d) %s.brCE %s.magCE (.cst 1208925819614629174706176 0) = true := by decide +kernel'
D = 'theorem d%d : discsOK (cfOf %d) (rmOf %d) (dOf %d 0) (dOf %d 1) = true := by decide +kernel'


def part_of(m): p = m.split('.'); return '.'.join([p[2], p[3], re.sub(r'_f\d+(_p\d+)?$', '', p[4])]) if len(p) == 5 and p[1] in ('CL', 'CLK', 'CLS', 'CT') else 'rest'
def width(V): return max(max(max(v), -min(v)) for v in V).bit_length() + 2
def pack(v, W):
    off = 1 << (W - 1); r = [a + off for a in v]; w = W
    while len(r) > 1: r = [r[i] | (r[i + 1] << w if i + 1 < len(r) else 0) for i in range(0, len(r), 2)]; w *= 2
    return r[0]
def par(x): return [int(v) for q in re.findall(r'(?m)^def Par(?:_\d+)? : List Nat := \[(.*)\]$', x) for v in q.split(', ')]


def data_file(m, x, out):
    Y = x.split('\n'); T = {}
    while Y[0].startswith('@') and ' ' in Y[0]: a, b = Y.pop(0).split(' ', 1); T[a] = b.split(' ')
    EQ = __import__('equations_' + ('minus' if '_em_f' in m else 'plus') + '_' + m.split('.')[3][2:]); B, st = [int(v) for v in T['@box']], [int(v) << 72 for v in T['@start']]; R = [(int(a, 16) << int(b)) + 1 for a, b in (v.split('.') for v in T['@radii'])]; n = len(B) // 6
    Ps = [C.certificate(EQ, B[6 * i:6 * i + 3], B[6 * i + 3:6 * i + 6], st[22 * i:22 * i + 22], R[22 * i:22 * i + 22], int(T['@form'][0][i if len(T['@form'][0]) > 1 else 0]), out) for i in range(n)]
    cb = [int(v) for q in re.findall(r'(?m)^def CBs(?:_\d+)? : List \(List Int\) := (\[\[.*\]\])$', x) for v in re.findall(r'-?\d+', q)]; Pr, RM, Pd = [], [], []
    for i, p in enumerate(par(x)): o = L.restrict(Ps[p], cb[6 * i:6 * i + 3], cb[6 * i + 3:6 * i + 6]); w = L.separate(o); Pr.append(o[:50]); RM.append(L.way_text(w, o)); Pd += L.discs(o, w)
    W, Wr, Wd = width(Ps), width(Pr), width(Pd); nat = lambda V, w: '[' + ', '.join('0x%x' % pack(v, w) for v in V) + ']'; S = {'Pr': lambda a, b: 'List Nat := ' + nat(Pr[a:b], Wr), 'RMs': lambda a, b: 'List RMode := [' + ', '.join(RM[a:b]) + ']', 'Pd': lambda a, b: 'List Nat := ' + nat(Pd[a:b], Wd)}
    Z = {'@W': 'def W : Nat := %d' % W, '@Ps': 'def Ps : List Nat := ' + nat(Ps, W), '@Wr': 'def Wr : Nat := %d' % Wr, '@Wd': 'def Wd : Nat := %d' % Wd}; o = []
    for l in Y:
        if l.startswith('@') and l not in Z: n, a, b = l[1:].split(' '); l = 'def %s : ' % n + S[n.split('_')[0]](int(a), int(b))
        o.append(Z.get(l, l))
    return o


def text(m, want, x, F, out):
    if m.split('.')[1] == 'CL': o = data_file(m, x, out)
    else:
        o = []; d = re.sub(r'_p\d+$', '', m).replace('.CLK.', '.CL.').replace('.CLS.', '.CL.'); ns = 'GBQ1E1C.C5.' + m.split('.')[3] + '.' + re.sub(r'_f\d+$', '', d.split('.')[-1])
        for l in x.split('\n'):
            if l.startswith('@K '): a, b = map(int, l.split()[1:]); o += [K % (i, i) for i in range(a, b)]
            elif l.startswith('@S '):
                a, b = map(int, l.split()[1:]); q = par(F[d][1])
                for i in range(a, b): o += [S % (i, q[i], i, i, i, ns, ns), D % ((i,) * 5)]
            else: o.append(l)
    t = '\n'.join(o)
    if hashlib.sha256(t.encode()).hexdigest()[:16] != want: raise RuntimeError('another checksum, not written')
    return t


def blocks(want=None):
    """{module: (16 digits, frame)} of each block of the table, or of the one that holds the module; blocks.tsv: cell, order of the masses and chart, block"""
    B = [l.rstrip('\n').split('\t') for l in open(DATA + '/blocks.tsv')]
    for b in dict.fromkeys(b for p, b in B if want is None or p == part_of(want)):
        t = subprocess.run(['zstd', '-dcq', '--long=27', DATA + '/frames/' + b], stdout=subprocess.PIPE, check=True).stdout.decode(); F = {}
        for r in t.split('\n@@@ ')[1:]: h, x = r.split('\n', 1); m, s = h.split(); F[m] = (s, x)
        yield F


def main():
    what, out = sys.argv[1], os.path.abspath(sys.argv[2]); part, parts = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, 1); n = bad = k = 0
    for F in blocks(None if what == 'all' else what):
        if what != 'all' and what not in F: break
        for m in (F if what == 'all' else [what]):
            k += 1
            if what == 'all' and k % parts != part: continue
            try: t = text(m, F[m][0], F[m][1], F, os.path.join(out, '.library'))
            except RuntimeError as e: print(m, e, file=sys.stderr, flush=True); bad += 1; continue
            f = os.path.join(out, m.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(f), exist_ok=True); g = f + '.part%d' % os.getpid()
            with open(g, 'w', encoding='utf-8') as h: h.write(t)
            os.replace(g, f); n += 1
    if what != 'all' and not n and not bad: sys.exit('not in the table: ' + what)
    print('texts written', n, 'not right', bad); sys.exit(1 if bad or not n else 0)


if __name__ == '__main__': main()
