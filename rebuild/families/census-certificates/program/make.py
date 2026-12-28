"""make.py MODULE OUT : writes the Lean text of one census module MixTMCensus<tag>_<k> to OUT/MixTMCensus<tag>_<k>.lean, out of the tables data/census_*.zst.

Table: S tag | M k chart width form | C number name box start how radii typ claim kind.  chart F = ordinary, H = large first variable, P = near a pole; form short = centre and preconditioner stored by their digits, newton = Lean runs the
iteration itself; box = centre and half width over 2^64 (= : the box of the certificate before); start = the start point, 12 floating-point numbers (or whole numbers over 2^64); how = kind of processor of the start inverse (see README) and numbers that came out
otherwise; radii = 3 (three times the first bound) or the 12 whole numbers, behind them the ratio in the comment line."""
import sys, os, re, subprocess, hashlib, bisect
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import census as Z


def start(s):
    """floating-point numbers of the search (then the text has x 2^64, rounded), or the whole numbers of the text themselves"""
    s = s.split(' ')
    if any('.' in v or 'e' in v for v in s): x = [float(v) for v in s]; return x, [int(round(v * Z.ONE)) for v in x]
    w = [int(v) for v in s]; return [v / Z.ONE for v in w], w


def certs(module):
    m = re.fullmatch(r'MixTMCensus(.*)_(\d+)', module); tag, k = m.groups() if m else (module[len('MixTMCensus'):], '-1'); D = HERE + '/../data/'; I = [l.rstrip('\n').split('\t') for l in open(D + 'INDEX.tsv')]; i = bisect.bisect_right([a[0] for a in I], tag) - 1
    if i < 0: sys.exit('not in the tables: ' + module)
    p = subprocess.Popen(['zstd', '-dcq', '--long=27', D + I[i][1]], stdout=subprocess.PIPE, text=True, encoding='utf-8'); on = 0; C = []; frame = []; box = head = None
    for l in p.stdout:
        if l[0] == '|':
            if on and head: frame.append(l[1:].rstrip('\n'))
            continue
        a = l.rstrip('\n').split('\t')
        if a[0] == 'S':
            if on: break
            on = a[1] == tag
        elif on and a[0] == 'M':
            if head: break
            if a[1] == k: head = (a[2], int(a[3]), a[4])
            box = None
        elif on and a[0] == 'C':
            if a[3] != '=': box = a[3]
            if head:
                b = list(map(int, box.split(' '))); n = len(b) // 2; x, w = start(a[4]); v = a[6].split(' '); r = None if a[6] == '3' else list(map(int, v[:12]))
                C.append(dict(no=int(a[1]), name=a[2], pc=b[:n], h=b[n:], x=x, x0=[(w[2 * j], w[2 * j + 1]) for j in range(6)], how=a[5], rad=r and (r[:6], r[6:]), said=v[12] if len(v) > 12 else None, typ=a[7], claim=a[8], kind=a[9]))
    p.stdout.close(); p.kill(); p.wait()
    if not head: sys.exit('not in the tables: ' + module)
    return head, C, frame


if __name__ == '__main__':
    m = sys.argv[1]; (chart, W, form), C, frame = certs(m); t = Z.text(m, chart, W, form, C, frame); os.makedirs(sys.argv[2], exist_ok=True); open('%s/%s.lean' % (sys.argv[2], m), 'w').write(t); print(hashlib.sha256(t.encode()).hexdigest(), m)
