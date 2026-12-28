#!/usr/bin/env python3
"""leaves.py MODULE [MODULE ..] OUT          writes the Lean texts of these modules (C42DT.<zero>.A<number>) to OUT/<their path>.lean
leaves.py all OUT [LANES]                 writes all of them; OUT = - writes nothing and compares each with data/sums.tsv.xz (with the environment variable SUMS_OUT a file with
                                          module and SHA-256 of every text as it was written)
The program chart_numbers has to be there: environment variable CHART_NUMBERS, or in ../build (make.sh compiles it).

data/leaves.zip has one member a zero, <zero>.txt, with two kinds of lines:
  A<number> TYPE FORM FIRST COUNT          a file: type of the chart (its equations: data/charts.txt), form of the theorems (FORMS below), number of its first leaf, number of leaves; then one line a leaf:
  p0 p1 p2 h0 h1 h2 ; x0 .. x19 ; r0 .. r9 ; e ; places
      middle and half widths of the box (unit 2^-12, or 2^-40 with a * in front), real and imaginary parts of the ten unknowns in the middle (unit 2^-12, only a start for Newton's method), the ten radii (unit 2^-40),
      the ten smaller bounds as one word of ten digits (int(0.9 r) plus the digit) or as ten numbers, and the places in which the text differs from the computed numbers (place:difference)"""
import hashlib, io, lzma, multiprocessing, os, subprocess, sys, zipfile
H = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
HEAD = '''import C42DT.Dat%s%s
import FGCE2.H.RelDecV2

/-! # C42DT.%s.%s (heavy54e1, 2026-12-22): typed compact leaves %d .. %d of zero %s, type %s -/

open ZC13H1.GCE2 HPS1G
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace C42DT.%s.%s
'''
LEAF = '''
noncomputable def z%(k)d : Nat := nat_lit %(z)d
noncomputable def y%(k)d : Nat := nat_lit %(y)d
theorem c%(k)d : checkProgLeaf HPS1S.LS 40 26 14 40 C42DT.Ty%(t)s.%(q)s.prog C42DT.Ty%(t)s.%(q)s.rows 10 %(b)s z%(k)d y%(k)d %(r)s %(e)s = true :=
  FGCE2.HD2.checkProgLeaf_of_fast4H _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide +kernel)
theorem h%(k)d : C42DT.%(h)s %(b)s z%(k)d %(r)s = true := by decide +kernel
'''
MORE = 'theorem n%(k)d : C42DT.NC.nzA %(n)d %(b)s z%(k)d %(r)s = true := by decide +kernel\n'
# form: number behind Dat, name of the data of the chart, the second test, number of the third test
FORMS = {'6': ('6', 'Dt.T', 'hold6 C42DT.Ty%(t)s.Dt.TH C42DT.Ty%(t)s.Hd6 C42DT.Ty%(t)s.Cs6', 0), '4': ('4', 'Dt.T', 'hold4 C42DT.Ty%(t)s.Dt.TH C42DT.Ty%(t)s.Hd4', 0),
         '3': ('', 'Dt.T', 'hold3 C42DT.Ty%(t)s.Dt.TH C42DT.Ty%(t)s.Hd', 0), 'n8': ('', 'Tt', 'hold6 C42DT.Ty%(t)s.Tt C42DT.Ty%(t)s.Hd []', 8), 'n6': ('', 'Tt', 'hold6 C42DT.Ty%(t)s.Tt C42DT.Ty%(t)s.Hd []', 6)}
WZ = [4 if g <= 1 else 3 if g <= 3 else 2 for g in range(7) for a in range(g + 1) for b in range(g - a + 1)]       # bytes of a coefficient of degree g
ZIP = ASK = None


def numbers(line):
    """the 1,680 numbers of the centre and the 800 of the inverse, by the program chart_numbers"""
    global ASK
    if ASK is None:
        p = os.environ.get('CHART_NUMBERS') or os.path.join(H, 'build', 'chart_numbers')
        ASK = subprocess.Popen([p, os.path.join(H, 'data', 'charts.txt')], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    ASK.stdin.write(line + '\n')
    ASK.stdin.flush()
    a = ASK.stdout.readline().split()
    if len(a) != 2480:
        raise RuntimeError('chart_numbers gave no answer')
    return list(map(int, a))


def packed(rows, widths):
    b = bytearray()
    for r in rows:
        for v, w in zip(r, widths):
            b += (2 * abs(v) + (v < 0)).to_bytes(w, 'little')
    return int.from_bytes(b, 'little')


def leaf(k, kind, form, line):
    box, x0, r, e, off = (line + ' ').split(' ; ')
    box = [int(v) for v in box[1:].split()] if box[0] == '*' else [int(v) << 28 for v in box.split()]
    r = [int(v) for v in r.split()]
    e = [int(.9 * v) + int(d) for v, d in zip(r, e)] if len(e) == 10 and ' ' not in e else [int(v) for v in e.split()]
    a = numbers('%s %s 26 14 %s' % (kind, ' '.join(map(str, box)), x0))
    for p in off.split():
        i, d = p.split(':')
        a[int(i)] += int(d)
    z = packed((a[168 * j + q:168 * (j + 1):2] for j in range(10) for q in (0, 1)), WZ)
    y = packed((a[1680 + 8 * j + q:1688 + 8 * j:2] for j in range(100) for q in (0, 1)), [3] * 4)
    d = dict(k=k, z=z, y=y, t=kind, q=FORMS[form][1], b='%s %s' % (box[:3], box[3:]), r=r, e=e, n=FORMS[form][3])
    d['h'] = FORMS[form][2] % d
    return LEAF % d + (MORE % d if d['n'] else '')


def zero(a):
    """all wanted files of one zero: (module, SHA-256)"""
    global ZIP
    name, want, out = a
    if ZIP is None:
        ZIP = zipfile.ZipFile(os.path.join(H, 'data', 'leaves.zip'))
    L = ZIP.read(name + '.txt').decode().split('\n')
    i, done = 0, []
    while i < len(L) and L[i]:
        file, kind, form, first, count = L[i].split()
        first, count = int(first), int(count)
        if want is None or file in want:
            n = 'C42DT.%s.%s' % (name, file)
            t = HEAD % (FORMS[form][0], kind, name, file, first, first + count - 1, name, kind, name, file)
            t += ''.join(leaf(first + k, kind, form, L[i + 1 + k]) for k in range(count)) + '\nend %s\n' % n
            b = t.encode()
            if out:
                p = os.path.join(out, 'C42DT', name)
                os.makedirs(p, exist_ok=True)
                q = os.path.join(p, '.%s.part%d' % (file, os.getpid()))
                with open(q, 'wb') as f:
                    f.write(b)
                os.replace(q, os.path.join(p, file + '.lean'))
            done.append((n, hashlib.sha256(b).hexdigest()))
        i += count + 1
    return done


def main():
    a = sys.argv[1:]
    if len(a) < 2:
        sys.exit(__doc__)
    sums = dict(l.split('\t') for l in lzma.open(os.path.join(H, 'data', 'sums.tsv.xz'), 'rt').read().split('\n') if l)
    if a[0] == 'all':
        out = None if a[1] == '-' else a[1]
        zeros = sorted({m.split('.')[1] for m in sums})
        jobs = [(z, None, out) for z in zeros]
        with multiprocessing.Pool(int(a[2]) if len(a) > 2 else os.cpu_count()) as p:
            got = [x for r in p.imap_unordered(zero, jobs, 1) for x in r]
    else:
        out, want = a[-1], {}
        for m in a[:-1]:
            if m not in sums:
                sys.exit('no such module: ' + m)
            want.setdefault(m.split('.')[1], set()).add(m.split('.')[2])
        got = [x for z, f in want.items() for x in zero((z, f, out))]
    if 'SUMS_OUT' in os.environ:
        with open(os.environ['SUMS_OUT'], 'w') as f:
            f.write(''.join('%s\t%s\n' % x for x in sorted(got)))
    bad = [m for m, s in got if sums[m] != s]
    print('texts %d, with another sum than in the list %d' % (len(got), len(bad)), *bad[:10])
    if a[0] == 'all' and len(got) != len(sums):
        sys.exit('%d texts are missing' % (len(sums) - len(got)))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
