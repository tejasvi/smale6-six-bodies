import json, os, re, subprocess, sys
sys.dont_write_bytecode = True
if __name__ == '__main__': sys.path.insert(0, os.path.abspath(sys.argv[1]))
import numpy as np
import tile_engine as SE
B4 = ((0, 0), (0, 1), (1, 0), (1, 1)); LOADED = None

def packed(f): return json.loads(subprocess.run(['zstd', '-dcq', '--long=27', f], stdout=subprocess.PIPE, check=True).stdout) if os.path.exists(f) else None

def table(data, tag): return packed('%s/classes/%s.json.zst' % (data, tag))

def states(f):

    J = packed(f); c = lambda v: np.array([complex(p, q) for p, q in zip(v[::2], v[1::2])]); return dict(a=c(J['a']), x=c(J['x'])[None], y=c(J['y'])[None], g=np.array([c(v) for v in J['g']])[None])

def edition(data, e):

    for l in open(data + '/editions.tsv'):
        a = l.rstrip('\n').split('\t')
        if a[0] == e: return a[1]
    raise SystemExit('no edition %s' % e)

def wants(R, data, f):

    first = f in R['m'] and any(u[0] == 'G' and u[6] == 'grpN' for p in R['m'][f][1] for r in p[2] for u in r[5]); return edition(data, 'grpN' if first else R['g'][0])

def load(root, planner):
    global LOADED
    assert LOADED in (None, planner), 'one edition a process'
    if LOADED is None: sys.path.insert(0, root + '/engine'); SE.load('%s/planners/%s' % (root, planner), '-', '-', root); LOADED = planner; attached()

class Tile:
    def __init__(s, R, start, bits=28):
        s.R, s.tag = R, R['t']; s.ed, s.box, s.T, s.G, s.C0, s.ghead, s.prog = R['g'][:7]; s.G = [tuple(x) for x in s.G]; s.C0 = tuple(s.C0); s.kl, s.kh = R['w'][:2]
        SE.tile(s.tag, s.G[0], s.G[1], s.C0, s.T, s.kl, s.kh, dict(skip=R.get('sk', 1.25), mu=R.get('mu', .1), win=.7, kind=(R.get('a') or {}).get('kind') or '')); ids, par, pl, cut = R['N']; k = dict(zip(ids, cut)); s.tree = {}
        for i, p, q in zip(ids, par, pl): s.tree[i] = (-1, s.C0, 0) if p < 0 else (p, s.child(s.tree[p][1], k[p], B4[q]), s.tree[p][2] + 2)
        cb = s.G[1] == (0, 0) and s.G[0][1] == 0 and s.G[0][0] != 0; done = {}
        for h, parts in R['m'].values():
            for p in parts:
                for r in p[2]:
                    for u in r[5]: done.setdefault(r[0], set()).update(u[1] if u[0] == 'G' else u[1:3] if u[0] == 'Q' else [u[1]])
        if R.get('i'):
            low = {i: set(done.get(i, ())) for i in s.tree}
            for i in sorted(s.tree, key=lambda i: -s.tree[i][2]):
                if s.tree[i][0] >= 0: low[s.tree[i][0]] |= low[i]
            for i in sorted((i for i in R['i'] if i in low), key=lambda i: s.tree[i][2]):
                q, up = s.tree[i][0], set()
                while q >= 0: up |= done.get(q, set()); q = s.tree[q][0]
                done.setdefault(i, set()).update(set(range(120)) - low[i] - up)
        nm = ((R.get('a') or {}).get('named') or {}).get('labels') or (); SE.PATH = (SE.Path if os.environ.get('ALONE') else SE.States)(states(start), s.box, s.C0, dict(smax=.2, bits=R.get('b', bits), caseb=cb), s.tree, *(() if os.environ.get('ALONE') else (done, nm))); SE.CUT = None

    def child(s, C, k, b):
        g1, g2 = s.G; a, d = [1 if x else -1 for x in b]
        if k == 'A': h = C[5] // 2; return (C[0], C[1], C[2], C[3] + (h << 30) * a, C[4] + (h << 30) * d, h)
        h = (C[2] + 1) // 2; o1, o2 = (C[2] - h) * a, (C[2] - h) * d; return (C[0] + o1, C[1] + o2, h, C[3] + g1[0] * o1 + g2[0] * o2, C[4] + g1[1] * o1 + g2[1] * o2, C[5])

    def file(s, f):

        if f in (s.R.get('y') or {}): return s.R['y'][f]
        head, parts = s.R['m'][f]; name = 'MMA_%s_%s' % (s.tag, f); head = head.replace('@_', 'MMA_%s_' % s.tag); out = []
        for nm, sub, rows, closed in parts:
            body, pins, skip = [], {}, set()
            for i, inl, C, kl, kh, us, old in rows:
                U = []
                for u in us:
                    u = list(u); k = {'S': 3, 'F': 2, 'G': 5, 'Q': 5, 'X': 2}[u[0]]; z = u[k]; u[k] = [complex(z[2 * q], z[2 * q + 1]) for q in range(len(z) // 2)]; U.append(tuple(u))
                b, p = SE.cell_text(i, tuple(C) if C else s.tree[i][1], kl or 1, kh or 0, U, inl); ns = 'MMA.%s.n%d' % (s.tag, i); body.append(b); pins[ns] = p; skip |= {(ns, n) for n in old or ()}
            SE.conv.SKIP = skip; out.append((nm, SE.final(name if not nm else 'MMA_%s_%s' % (s.tag, nm), sub if nm else head, '\n'.join(body), pins, bool(closed))))
        if out[0][0] == '': return out[0][1]
        return head + '\n\n'.join('/-! ### MMA_%s_%s -/\n\n%s' % (s.tag, nm, t.strip('\n')) for nm, t in out) + '\n'

def attached():

    P, N = SE.g['P'], sys.modules['ptm_pp_gen_v1']; miss = [n for n, ok in (('tracking', getattr(P.track, '__module__', '') == 'fasttrack_v7'), ('Newton steps', getattr(N.newton, '_fn_orig', None) is not None), ('fits', type(P.taylor3).__name__ == '_Checked')) if not ok]
    if miss and os.environ.get('TILE_PLAIN') != '1': raise SystemExit('the parts of program/fast are not in place (%s): build them anew with program/fast/build.sh; with TILE_PLAIN=1 the files are written without them, right but with other last digits' % ', '.join(miss))

def main():
    root, data, out = sys.argv[1:4]; os.makedirs(out, exist_ok=True); cur = last = None
    for name in sys.argv[4:]:
        q = name.split('_', 2); tag = q[1] if q[0] == 'MMA' else name; part = q[2] if len(q) > 2 else None
        if tag != last: last, saved, R, cur = tag, packed('%s/trees/%s.json.zst' % (data, tag)) or {}, None, None
        if part is None or part not in saved:
            if R is None: R = table(data, tag)
            if R is None or part is not None and part not in R['m'] and part not in (R.get('y') or {}): raise SystemExit('no file %s' % name)
        for f in [part] if part else sorted(saved) + sorted(R['m']) + sorted(R.get('y') or {}):
            if f in saved:
                p = '%s/MMA_%s_%s.lean' % (out, tag, f); open(p + '.part', 'w').write(saved[f]); os.replace(p + '.part', p); continue
            w = wants(R, data, f)
            if LOADED not in (None, w): subprocess.run([sys.executable, '-s', os.path.abspath(__file__), root, data, out, 'MMA_%s_%s' % (tag, f)], check=True); continue
            if cur is None: load(root, w); cur = Tile(R, '%s/start/%s.json.zst' % (data, tag))
            SE.GUARD.clear(); t = cur.file(f); print('GUARD', f, SE.GUARD, flush=True) if os.environ.get('GUARD') else None; p = '%s/MMA_%s_%s.lean' % (out, tag, f); open(p + '.part', 'w').write(t); os.replace(p + '.part', p)

if __name__ == '__main__':
    main()
