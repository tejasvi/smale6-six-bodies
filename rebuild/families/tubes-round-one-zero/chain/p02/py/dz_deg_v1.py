import sys, json, os, importlib, collections, time
AR = sys.argv[:]; sys.argv = ['x', 'IN', 'OUT', '20', '900', '1', '012']; A = '@ROOT@/'; sys.path[:0] = [A + 'p02/py']
if AR[3] != 'dz_prog_v9': sys.modules['dz_prog_v9'] = importlib.import_module(AR[3])
import dz_group_v1 as GR; D = GR.D
def one(a):
    rec, sgn, W, u, p = a; D.setw(W); t0 = time.process_time(); R = GR.Rec(rec, p)
    if not R.ok: return rec['id'], u, 'no record', 0
    try: b = R.box([], sgn); return rec['id'], u, b.kind or b.why.split(' ')[0], time.process_time() - t0
    except Exception as ex: return rec['id'], u, 'error ' + type(ex).__name__, 0
if __name__ == '__main__':
    from multiprocessing import get_context
    P = {}
    for l in open(AR[2]):
        if l.strip(): o = json.loads(l); P[o['id']] = o
    J = []
    for l in [l for l in open(AR[1]) if l.strip()][:int(AR[5])]:
        o = json.loads(l); par = P[o['cert_id']]; rec = {c: par[c] for c in ('id', 'chart', 'box', 'seed', 'radii', 'orders', 'kit') if c in par}; rec['cls'] = 'mix1'; sgn = 1 if o['lift'] == 'A' else -1
        for u in [int(x) for x in AR[6].split(',')]:
            S = {tuple((int(a), int(k)) for a, k in q['path'][:len(q['path']) - u]) for q in o['parts'] if q['kind'] == 'dz'}; J += [(rec, sgn, int(o['W']), u, [list(x) for x in s]) for s in sorted(S)]
    S = collections.defaultdict(collections.Counter); T = collections.Counter()
    with get_context('fork').Pool(int(AR[4])) as Q:
        for c, u, k, t in Q.imap_unordered(one, J, chunksize=2): S[c, u][k] += 1; T[u] += t
    for k in sorted(S): print('DEG', os.environ.get('DZ_DEG', 5), k, 'boxes', sum(S[k].values()), dict(S[k]))
    print('seconds', dict(T))
