#!/usr/bin/env python3

import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import conv_w_v1 as V1
LIBH = 'lib'
NAMES = {'lib/%s.olean' % l.strip() for l in open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'library_names.txt'))}
_ex = lambda p, f=os.path.exists: p in NAMES or f(p)

def _exists(p):
    return _ex(p) or '/NPSREF1G/T_' in p and any(_ex(p.replace('/NPSREF1G/T_', '/NPSREF1%s/T_' % q)) for q in 'HJ')

V1.os.path.exists = _exists

def conv(t):
    r = V1.conv(t)
    if r is None: return None
    a, b = r.split('\n', 1); x = a.rsplit('.', 1)[1]
    if LIBH and not _ex('%s/NPSREF1G/%s.olean' % (LIBH, x)): a = 'import NPSREF1%s.%s' % (next(q for q in 'HJ' if _ex('%s/NPSREF1%s/%s.olean' % (LIBH, q, x))), x)
    return a + '\n' + b

OLD = '  tube := by decide +kernel\n'

def block(t):

    if ': MmGrp.GrpT :=' not in t or OLD not in t: return None, 0, 0
    p = [m.start() for m in re.finditer(r'^/-!', t, re.M)]
    if not p: return None, 0, t.count(OLD)
    head, S = t[:p[0]], [t[a:b] for a, b in zip(p, p[1:] + [len(t)])]; imp, n, k = [], 0, 0
    if not head.startswith('import '): return None, 0, t.count(OLD)
    for i, s in enumerate(S):
        if OLD not in s: continue
        r = conv(head_plain(head) + s) if 'NPSREF1G' not in s else None
        if r is None: k += s.count(OLD); continue
        a, b = r.split('\n', 1); assert a.startswith(('import NPSREF1G.T_', 'import NPSREF1H.T_', 'import NPSREF1J.T_')) and b.startswith(head_plain(head)), a
        S[i] = b[len(head_plain(head)):]; n += 1
        if a not in imp: imp.append(a)
    if not n: return None, 0, k
    hl = head.split('\n'); imp = [x for x in imp if x not in hl]
    return '\n'.join(hl[:1] + imp + hl[1:]) + ''.join(S), n, k

def head_plain(h):

    return '\n'.join(l for l in h.split('\n') if not l.startswith(('import NPSREF1G', 'import NPSREF1H', 'import NPSREF1J')))

def main():
    fs = sys.argv[1:]; pend = '--pending' in fs; nf = ch = g = kp = 0
    for f in fs:
        if f == '--pending' or (pend and _ex(f[:-5] + '.ok')): continue
        nf += 1
        try: t = open(f).read()
        except OSError: continue
        n, a, k = block(t); g += a; kp += k
        if n is None: continue
        open(f + '_w2', 'w').write(n)
        if not _ex(f + '_old'): os.replace(f, f + '_old')
        os.replace(f + '_w2', f); ch += 1
    print('CONV_W2 files %d changed %d groups %d kept %d' % (nf, ch, g, kp))

if __name__ == '__main__': main()
