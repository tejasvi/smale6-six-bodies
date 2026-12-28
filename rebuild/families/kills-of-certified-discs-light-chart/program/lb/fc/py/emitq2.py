"""emitq2.py (maker02, 2026-12-23): packed Lean data for whole-cell kills, both lifts, digits = maker09's lists (gen_cert_v1.polys / entry, frozen copy ext/kg_gen_cert_v1.py).
emitq2.py CELL N/PER OUTDIR [DIR]: module R0SC.KQ<cell>_<n> with the roots of its group; per root r: data r<r> : QX, lift 2 = r<r>.neg md kb kp, theorems r<r>_p, r<r>_m : boxF .. = true.  Only pairs that the twin closes; the open ones are listed in the header.
Also OUTDIR/<module>.json (root, lift, stage, ks)."""
from twinq import *
import kg_gen_cert_v1 as KG
S128 = 1 << 128; MON6 = [(a, b, c) for a in range(7) for b in range(7 - a) for c in range(7 - a - b)]
z_ = lambda x: '(%d)' % x if x < 0 else '%d' % x
def pack(D, w):
    N = 0; g = dict(D); h = 1 << (w - 1); assert all(m in set(MON6) and abs(v) < h for m, v in g.items())
    for m in reversed(MON6): N = (N << w) | (g.get(m, 0) + h)
    return hex(N)
def packA(L):
    N = 0
    for a in reversed(L): assert max(a) < 64; N = (N << 18) | (a[0] | a[1] << 6 | a[2] << 12)
    return hex(N)
def lists(d): P = KG.polys(d); return [KG.entry(P[j], d['rR'][j], d['rI'][j]) for j in range(7)]
def runY(d, Y, lift):
    """twin with the lists Y (digits and enlarged radii)"""
    D = []
    for a, b, r in Y: a, b = dict(a), dict(b); ks = set(a) | set(b); D.append(({m: a.get(m, 0) for m in ks}, {m: b.get(m, 0) for m in ks}))
    e = dict(d, rR=[y[2] for y in Y], rI=[y[2] for y in Y]); return run(e, D, lift=lift)
class TabQ:
    def __init__(s): s.ops, s.ix = [], {2: 0}
    def need(s, n):
        if n in s.ix: return s.ix[n]
        op = '.base 0' if n == 1 else '.mul %d %d' % (s.need(n - 2), s.need(2)); s.ops.append(op); s.ix[n] = len(s.ops); return s.ix[n]
    def pos(s, n): return 0 if n == 0 else len(s.ops) + 1 - s.ix[n]
def data(d, Y, o, o2):
    """one structure for both lifts: the annotations of the longer run"""
    P = PR[o['kd']]; n1 = P['n1']; n2 = len(P['steps']) - P['n0'] - n1; T = TabQ(); A = o['ann'] if len(o['ann']) >= len(o2['ann']) else o2['ann']; k = min(len(o['ann']), len(o2['ann'])); assert o['ann'][:k] == o2['ann'][:k]
    for a in A:
        for n in a:
            if n: T.need(n)
    an = [tuple(T.pos(n) for n in a) for a in A]; two = len(A) > n1; l1g = sum(abs(v) for _, v in Y[1][0]) + sum(abs(v) for _, v in Y[1][1]) + 2 * Y[1][2] + 64; QS = math.isqrt(l1g * S64) + 1; aw = o['aw'].c; ks = o['ks']
    return dict(kd='.' + o['kd'], sg=z_(d['sg']), c2=d['pc'][0], h2=d['h'][0], c3=d['pc'][1], h3=d['h'][1], cs=d['pc'][2], hs=d['h'][2], QS=QS, ys='unpY [' + ',\n    '.join('(%s,\n     %s, %d)' % (pack(a, 96), pack(b, 96), r) for a, b, r in Y) + ']', fr='[' + ', '.join(z_(x) for x in o['fr']) + ']', O='[' + ', '.join(T.ops) + ']',
                md='true' if o['stage'] == 1 else 'false', kb=z_(ks.get('b', 0)), kp=z_(ks.get('p', 0)), A1='unpA %d %s' % (n1, packA(an[:n1])), A2='unpA %d %s' % (n2, packA(an[n1:])) if two else 'List.replicate %d ⟨0, 0, 0⟩' % n2), [(m, int(round(v * S128))) for m, v in zip(MON, aw.real)], [(m, int(round(v * S128))) for m, v in zip(MON, aw.imag)]
def module(name, recs):
    T_ = ['import R0SC.BoxQ2', '', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '']; B = []; ths = []; info = []; aw0 = None
    for d in recs:
        Y = lists(d); o, o2 = runY(d, Y, 1), runY(d, Y, -1); r = 'r%d' % d['root']; D, wr, wi = data(d, Y, o, o2)
        if aw0 is None: aw0 = (wr, wi); B += ['def awr : Dig := unp 160 mon6 %s' % pack(wr, 160), 'def awi : Dig := unp 160 mon6 %s' % pack(wi, 160), '']
        D['awr'], D['awi'] = 'awr', 'awi'; B += ['/-- root %d, kind %s, sign %+d -/' % (d['root'], d['kind'], d['sg']), 'def %s : QX where' % r] + ['  %s := %s' % kv for kv in D.items()] + ['']
        ks = o2['ks']; neg = '%s.neg %s %s %s' % (r, 'true' if o2['stage'] == 1 else 'false', z_(ks.get('b', 0)), z_(ks.get('p', 0)))
        if o['ok']: B += ['theorem %s_p : boxF %s = true := by decide +kernel' % (r, r)]; ths.append(r + '_p')
        if o2['ok']: B += ['theorem %s_m : boxF (%s) = true := by decide +kernel' % (r, neg)]; ths.append(r + '_m')
        B.append(''); info.append(dict(cell=d['cell'], root=d['root'], kind=d['kind'], sg=d['sg'], p=[o['ok'], o['stage'], o['open'], o['ks']], m=[o2['ok'], o2['stage'], o2['open'], o2['ks']]))
    op = ['%d%s' % (i['root'], l) for i in info for l, k in (('w', 'p'), ('negD w', 'm')) if not i[k][0]]
    T_ += ['/-! # R0SC.%s (written by fc/py/emitq2.py, maker02, 2026-12-23): whole-cell kills of cell %s, roots %s, both lifts%s.  Digits = maker09\'s lists (gen_cert_v1). -/' % (name, recs[0]['cell'], ', '.join(str(d['root']) for d in recs), '; open (label 1): ' + ', '.join(op) if op else ''), '', 'namespace R0SC.%s' % name, 'open R0SC.Box MixTM5', '']
    return '\n'.join(T_ + B + ['end R0SC.%s' % name, ''] + ['#print axioms R0SC.%s.%s' % (name, t) for t in ths] + ['']), info
if __name__ == '__main__':
    cell, npr, out = sys.argv[1:4]; n, per = [int(x) for x in npr.split('/')]; dr = sys.argv[4] if len(sys.argv) > 4 else 'g1'; roots = sorted(int(f.split('_')[-1][:-5]) for f in __import__('glob').glob(F_ + 'gch/%s/c_%s_*.json' % (dr, cell)))[n * per:(n + 1) * per]; nm = 'KQ%s_%d' % (cell, n)
    recs = [json.load(open(F_ + 'gch/%s/c_%s_%d.json' % (dr, cell, r))) for r in roots]; tx, info = module(nm, recs); os.makedirs(out, exist_ok=True); open('%s/%s.lean' % (out, nm), 'w').write(tx); json.dump(info, open('%s/%s.json' % (out, nm), 'w')); print(nm, 'roots', roots, 'bytes', len(tx), 'open', [(i['root'], k) for i in info for k in 'pm' if not i[k][0]])
