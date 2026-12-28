"""make_texts.py NAME OUT          one file
make_texts.py @LIST OUT LANES    the names in the file LIST, one a line
make_texts.py all OUT LANES      all files
A square is always computed as a whole; the files that were asked for are taken from it. Every text is held against its SHA-256 in data/sums.tsv; one with another sum is
named, and the program ends with code 3."""
import hashlib, os, re, shutil, subprocess, sys, tempfile
from fractions import Fraction as F
H = os.path.dirname(os.path.abspath(__file__)); D = H + '/../data/'; sys.dont_write_bytecode = True; sys.path.insert(0, H)
import divide
SQ = dict(l.rstrip('\n').split('\t') for l in open(D + 'squares.tsv', encoding='utf-8')); SUM = dict(l.split() for l in open(D + 'sums.tsv', encoding='utf-8'))
square = lambda n: n[5:].rsplit('_', 1)[0]
def place(q):
    """centre and half width 2^-h of a square out of its name"""
    m = re.match(r'P[MP]_u([PM])(\d+)_v([PM])(\d+)_h(\d+)((?:_q[01][01])*)$', q); h = int(m[5]); s = {'P': 1, 'M': -1}; u, v = F(s[m[1]] * int(m[2]), 2 ** h), F(s[m[3]] * int(m[4]), 2 ** h)
    for a, b in re.findall(r'_q([01])([01])', m[6]): h += 1; u += F(2 * int(a) - 1, 2 ** h); v += F(2 * int(b) - 1, 2 ** h)
    return str(u), str(v), h
def one(a):
    """a square and the files wanted of it"""
    q, names, out = a; u, v, h = place(q); T = tempfile.mkdtemp(); w = T + '/w'; os.makedirs(w); env = dict(os.environ, OMP_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1'); prog = SQ[q]; R = []; sizes = {}
    if prog == 'second/box.py': env['PLACES'] = '128'; env['PICKS'] = T + '/picks'; open(T + '/picks', 'w').writelines(l.split('\t', 1)[1] for l in open(D + 'picks.tsv', encoding='utf-8') if l.split('\t', 1)[0] == q); c = [q, u, v, str(h), w, '1']
    else: env['PLACES'] = '256'; c = ['--tile-id', q, '--sg3', '1', '--use-tv', '0', '--u0=' + u, '--v0=' + v, '--hexp', str(h), '--max-depth', '15', '--classes-per-part', '24', '--cls-chunk', '6', '--nkb', '--out-dir', w]
    p = subprocess.run([sys.executable, '-B', H + '/launch.py', prog] + c, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env, cwd=T)
    for n in names:
        f = '%s/%s.lean' % (w, n)
        if not os.path.exists(f): R.append((n, None, p.stdout[-300:].replace('\n', ' | '))); continue
        t = open(f, encoding='utf-8').read(); g = lambda x: hashlib.sha256(x.encode()).hexdigest()
        if g(t) != SUM[n] and prog == 'first/follow_t.py':      # nine squares had two more steps, which took only the files that had not been compiled before them
            if not sizes: sizes.update(divide.sizes(open(w + '/' + x, encoding='utf-8').read() for x in os.listdir(w) if x.endswith('.lean')))
            t = next((x for x in (divide.mark(t), divide.divide(divide.mark(t), sizes)) if g(x) == SUM[n]), t)
        k = '%s/.%s.%d' % (out, n, os.getpid()); open(k, 'w', encoding='utf-8').write(t); os.replace(k, '%s/%s.lean' % (out, n)); R.append((n, g(t), len(t)))
    shutil.rmtree(T); return R
def main():
    if len(sys.argv) < 3: sys.exit(__doc__)
    w, out = sys.argv[1:3]; lanes = int(sys.argv[3]) if len(sys.argv) > 3 else 1; L = list(SUM) if w == 'all' else open(w[1:]).read().split() if w[0] == '@' else [w]; bad = [n for n in L if n not in SUM]
    if bad: sys.exit('no file of this folder: ' + ' '.join(bad[:5]))
    os.makedirs(out, exist_ok=True); out = os.path.abspath(out); G = {}
    for n in L: G.setdefault(square(n), []).append(n)
    J = [(q, N, out) for q, N in sorted(G.items(), key=lambda z: -sum(square(n) == z[0] for n in z[1]))]; good = 0; raw = open(os.environ['RAW'], 'w') if os.environ.get('RAW') else None
    if lanes > 1 and len(J) > 1:
        from concurrent.futures import ThreadPoolExecutor; R = ThreadPoolExecutor(lanes).map(one, J)
    else: R = map(one, J)
    for r in R:
        for n, h, size in r:
            if raw and h: raw.write('%s\t%s\n' % (n, h)); raw.flush()
            good += h == SUM[n]; print('%s %s' % (n, 'right, %d bytes' % size if h == SUM[n] else 'FAILED: %s' % size if h is None else 'HAS ANOTHER SUM (other last digits, or a fault)'), flush=True)
    print('%d files, %d right' % (len(L), good)); sys.exit(0 if good == len(L) else 3)
if __name__ == '__main__': main()
