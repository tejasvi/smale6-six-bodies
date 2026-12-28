""
import sys, json, time, collections, os
AR = sys.argv[:]; sys.argv = ['x', 'IN', 'OUT', '20', '900', '1', '012']; sys.path.insert(0, '@KIT@/kb/src/s02/py')
import dz_tree_v26 as D
T, G, SZ, C, E, RT = D.T, D.G, D.SZ, D.G.C, D.G.E, D.G.RT; iv = lambda q: [int(v) for v in q]
CERT, DZ, MS, V6, PAIR = 6., 6.7, 1.5, 14., 14.; DM = int(os.environ.get('DZ_DM', 2)); prg, ou = G.X5.rows('factored')
class Rec:
    """a fresh record on the box p of the census record, its environment of nine registers (kept)"""
    def __init__(s, rec, p):
        r = D.ask(rec, [p])[0] if p else {k: rec[k] for k in ('box', 'seed', 'radii')}; s.ok = r is not None; s.p = p
        if not s.ok: return
        s.r = dict(box={k: iv(r['box'][k]) for k in ('pc', 'h')}, seed=dict(x0=[iv(v) for v in r['seed']['x0']], Y0=[[iv(v) for v in w] for w in r['seed']['Y0']]), radii={k: iv(r['radii'][k]) for k in ('rR', 'rI')})
        c = dict(pc=s.r['box']['pc'], h=s.r['box']['h'], x0=s.r['seed']['x0'], y0=s.r['seed']['Y0'], rR=s.r['radii']['rR'], rI=s.r['radii']['rI']); s.c = c; s.KM, _, s.env = G.root_env(c, D.KS)
    def box(s, rel, sgn):
        """the leaf on the sub-box rel of this record"""
        pc, h = [v / 2 ** 64 for v in s.c['pc']], [v / 2 ** 64 for v in s.c['h']]; env = s.env
        for ax, k in rel: env = [RT.cres(s.KM, ax, bool(k), z) for z in env]; h[ax] /= 2; pc[ax] += h[ax] if k else -h[ax]
        b = D.Box.__new__(D.Box); b.__dict__.update(lim=99, md=(1, 1), path=rel, kind=None, why='', ax=None, sgn=sgn, up=0, sc=0., e14=None, share=None, rel=[list(q) for q in rel], rec=s.c, bx=(pc, h))
        e9 = b.e9 = [T.ccast(s.KM, D.K, z) for z in env[:9]]; mt = G.try_m(D.K, D.O, e9, [(int(a), bool(k)) for a, k in rel], sgn)
        if mt: b.kind = 'm'; b.tx = '.a (%s)' % mt; return b
        rg = SZ.regs(D.K, D.O, e9)
        if rg is None: b.why = 'registers'; return b
        b.e14 = e9 + rg[0]; b.rtx = rg[1]; b.core(D.JS, False)
        def again(md): b.kind = None; b.why = ''; b.sc = 0.; [b.__dict__.pop(q, None) for q in ('fs', 'l1', 'tl', 'wd')]; b.core(D.JS, True)
        b.more(again); return b
    def close(s, rel, sgn, dm):
        """leaves over the sub-box rel, at most dm halvings"""
        b = s.box(rel, sgn); s.n += 1
        if b.kind: return [b]
        if dm == 0: return None
        for ax in sorted(range(3), key=lambda a: -(b.share[a] if b.share is not None else 0))[:2]:
            a = s.close(rel + [[ax, 0]], sgn, dm - 1); c = a and s.close(rel + [[ax, 1]], sgn, dm - 1)
            if c: return a + c
        return None
def own(p): return {'dz': CERT + (DZ if '.dz' in p['leaves'][0] else MS) * len(p.get('leaves', [0])) if p['kind'] == 'dz' else 0, 'v6': V6, 'pair': PAIR}[p['kind']]
def tree(ps):
    if len(ps) == 1 and not ps[0]: return '.leaf'
    ax = ps[0][0][0]; assert all(q and q[0][0] == ax for q in ps); return '(.node %d %s %s)' % (ax, tree([q[1:] for q in ps if q[0][1] == 0]), tree([q[1:] for q in ps if q[0][1] == 1]))
def group(rec, sgn, parts, until, log):
    """new list of parts"""
    def go(p, L):
        old = sum(own(q) for q in L)
        if len(L) == 1 and L[0]['kind'] == 'dz' or time.process_time() > until: return L, old
        R = Rec(rec, p) if len(p) >= 1 else None; new = None
        if R is not None and R.ok:
            R.n = 0; t0 = time.process_time(); O = sorted(L, key=lambda q: len(q['path'])); M = {}; cost = CERT; bad = None
            for q in O:
                rel = [[int(a), int(k)] for a, k in q['path'][len(p):]]; x = R.close(rel, sgn, DM if q['kind'] != 'dz' else 1)
                if x is None: bad = (q['kind'], len(rel)); break
                M[id(q)] = x; cost += sum(DZ * getattr(b, 'nrun', 1) if b.kind == 'z' else MS for b in x)
                if cost > old: bad = 'dear'; break
            log.append((len(p), len(L), 'ok' if bad is None else bad, R.n, round(time.process_time() - t0, 1)))
            if bad is None:
                X = [b for q in L for b in M[id(q)]]; new = [dict(path=[list(q) for q in p], kind='dz', rec=R.r, tree=tree([[tuple(z) for z in b.path] for b in X]), leaves=[b.tx for b in X], labels=[getattr(b, 'lab', []) for b in X])], cost
        elif R is not None: log.append((len(p), len(L), 'no record', 0, 0))
        if new or len(L) == 1: return new or (L, old)
        ax = L[0]['path'][len(p)][0]; a = [go(p + [[ax, k]], [q for q in L if int(q['path'][len(p)][1]) == k]) for k in (0, 1)]; return a[0][0] + a[1][0], a[0][1] + a[1][1]
    return go([], parts)
if __name__ == '__main__':
    P = {}
    for l in open(AR[2]):
        if l.strip(): o = json.loads(l); P[o['id']] = o
    L = [l for l in open(AR[1]) if l.strip()][int(AR[4]):int(AR[4]) + int(AR[5])]; tot = collections.Counter()
    with open(AR[3], 'a') as g:
        for l in L:
            o = json.loads(l); par = P[o['cert_id']]; sgn = 1 if o['lift'] == 'A' else -1; D.setw(int(o['W'])); rec = {c: par[c] for c in ('id', 'chart', 'box', 'seed', 'radii', 'orders', 'kit') if c in par}; rec['cls'] = 'mix1'; t0 = time.process_time(); log = []
            old = sum(own(p) for p in o['parts']); N, c = group(rec, sgn, o['parts'], t0 + float(AR[6] if len(AR) > 6 else 600), log); t = time.process_time() - t0
            k = lambda Q: dict(collections.Counter(p['kind'] for p in Q)); lf = sum(len(p['leaves']) for p in N if p['kind'] == 'dz'); nm = sum(1 for p in N if p['kind'] == 'dz' for x in p['leaves'] if x.startswith('.a'))
            print(o['cert_id'], o['lift'], 'old', k(o['parts']), '%.0f s' % old, '-> new', k(N), 'leaves', lf, 'mass sign', nm, '%.0f s' % c, 'python %.0f s' % t, log[:14], flush=True); tot['old'] += old; tot['new'] += c; tot['py'] += t; tot['n'] += 1
            g.write(json.dumps(dict(o, parts=N, regrouped=1)) + '\n'); g.flush()
    print('SUM', dict(tot))
