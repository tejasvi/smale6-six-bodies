"""texts.py MODULE OUT              writes the Lean text of MODULE (C3ARIBH1.. or C3RD..) below OUT
texts.py all OUT [PART PARTS]     every text of the table, or one of PARTS equal shares

data/pieces.zst has one line for every piece (pieces.py says what is in it), data/frames the texts with marks in place of the numbers:
  def n<i> : .. := @d      the packed piece of this name, in decimal digits; @x = in hexadecimal digits
  @R name name ..          in front of a text that shows pieces of other files: their names; @x<i>; = the packed piece number i of this list, @v<i>; = its view: box, polynomials, scales and radii written out
A text is written only when the first 16 digits of its SHA-256 are those of the table."""
import sys, os, re, subprocess, hashlib
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, '..', 'data'); sys.dont_write_bytecode = True; sys.path.insert(0, HERE)
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
import pieces as P
LINES = {}


def opened(f): return subprocess.run(['zstd', '-dcq', '--long=27', os.path.join(DATA, f)], stdout=subprocess.PIPE, check=True).stdout.decode()
def piece(name, out):
    if not LINES: LINES.update((l.split('\t', 1)[0], l) for l in opened('pieces.zst').split('\n') if l)
    return P.from_line(LINES[name], out)


def view(p):
    n, (C, K, r, s), b = p; c = ', '.join; return '⟨(%d, 0), %d, (%d, %d), %d, [%s], [%s], (%d / %d : ℚ), (%d / %d : ℚ)⟩' % (*b, c('[' + c('[' + c('(%d, %d)' % (q[i], q[i + 1]) for i in range(0, len(q), 2)) + ']' for q in p_) + ']' for p_ in C), c(map(str, K)), *r, *s)


def text(m, want, x, out):
    if x.startswith('@R '): h, x = x.split('\n', 1); L = [piece(k, out) for k in h.split(' ')[1:]]; X = {i: '0x%x' % p[0] for i, p in enumerate(L)}; x = re.sub(r'@x(\d+);', lambda q: X[int(q[1])], x); x = re.sub(r'@v(\d+);', lambda q: view(L[int(q[1])]), x)
    else: x = re.sub(r'(?m)^(def (\w+) : \S+ := )@([dx])$', lambda q: q[1] + ('%d' if q[3] == 'd' else '0x%x') % piece(m + '.' + q[2], out)[0], x)
    if hashlib.sha256(x.encode()).hexdigest()[:16] != want: raise RuntimeError('another checksum, not written')
    return x


def main():
    what, out = sys.argv[1], os.path.abspath(sys.argv[2]); part, parts = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, 1); n = bad = k = 0; lib = os.path.join(out, '.library')
    for b in sorted(os.listdir(DATA + '/frames')):
        if what != 'all' and not what.startswith(b[:-4].split('-')[0] + '.'): continue
        for r in opened('frames/' + b).split('\n@@@ ')[1:]:
            h, x = r.split('\n', 1); m, want = h.split(); k += 1
            if m != what if what != 'all' else k % parts != part: continue
            try: t = text(m, want, x, lib)
            except RuntimeError as e: print(m, e, file=sys.stderr, flush=True); bad += 1; continue
            f = os.path.join(out, m.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(f), exist_ok=True); g = f + '.part%d' % os.getpid()
            with open(g, 'w', encoding='utf-8') as h_: h_.write(t)
            os.replace(g, f); n += 1
    if what != 'all' and not n and not bad: sys.exit('not in the table: ' + what)
    print('texts written', n, 'not right', bad); sys.exit(1 if bad or not n else 0)


if __name__ == '__main__': main()
