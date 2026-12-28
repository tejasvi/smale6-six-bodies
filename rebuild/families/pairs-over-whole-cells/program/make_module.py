"""make_module.py MODULE OUT                  the Lean text of one module (GP3F.KG2, KG3, KG4, KL4, KR2, KS2, KC2, QRP, QG5) at OUT/<path>.lean
make_module.py --all BLOCK OUT [PROCESSES]    every module of the table data/<BLOCK>.zst
make_module.py --sums BLOCK [PROCESSES]       MODULE TAB SHA-256 of its text for every module of the table, no file is written"""
import hashlib, multiprocessing, os, sys
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tables, texts

def put(out, name, text):
    p = os.path.join(out, name.replace('.', '/') + '.lean'); os.makedirs(os.path.dirname(p), exist_ok=True); q = p + '.part%d' % os.getpid()
    with open(q, 'w') as f: f.write(text)
    os.replace(q, p)

def modules(G, wanted=None, kernel=True, joined=True):
    """name and text of the modules of a pair or group; wanted = numbers of its kernel modules"""
    if kernel:
        tables.fill(G, wanted)
        for j, (m, cs) in enumerate(G['modules']):
            if wanted is None or j in wanted:
                t = texts.kernel_module(m, cs, G)
                if G['light']: a, t = texts.light_and_top(t, G['light']); yield m.replace('GP3F.KG4.', 'GP3F.KL4.'), a
                yield m, t
    if joined and G['module']:
        t = texts.joining_module(G)
        if G.get('parts'): yield from texts.group_in_parts(t, G['depth']).items()
        else: yield G['module'], t

T = OUT = None
def pieces():
    """pairs whole, large groups in pieces of 20 kernel modules"""
    for s, e in sorted(T.pairs.items(), key=lambda x: -x[1]['certs']):
        n = (e['certs'] - 1) // e.get('per', 12) + 1
        if n <= 60: yield s, None, True, True
        else: yield s, None, False, True; yield from ((s, (j, min(j + 20, n)), True, False) for j in range(0, n, 20))

def piece(a):
    s, w, kernel, joined = a; r = []
    for m, t in modules(T.pair(s), set(range(*w)) if w else None, kernel, joined):
        if OUT: put(OUT, m, t); r.append(m)
        else: r.append('%s\t%s' % (m, hashlib.sha256(t.encode()).hexdigest()))
    return r

def main():
    global T, OUT
    if len(sys.argv) < 3: sys.exit(__doc__)
    if sys.argv[1] in ('--all', '--sums'):
        write = sys.argv[1] == '--all'; T = tables.Table(sys.argv[2]); OUT = sys.argv[3] if write else None; rest = sys.argv[4 if write else 3:]; tables.series_program(); n = 0
        with multiprocessing.get_context('fork').Pool(int(rest[0]) if rest else 1) as P:
            for r in P.imap_unordered(piece, pieces(), chunksize=1):
                n += len(r)
                if not write: print('\n'.join(r), flush=True)
        if write: print('files written', n)
        return
    name, out = sys.argv[1:3]; w = name.split('.')
    if w[0] != 'GP3F' or len(w) < 3 or w[1] not in ('KG2', 'KG3', 'KG4', 'KL4', 'KR2', 'KS2', 'KC2', 'QRP', 'QG5'): sys.exit('not a module of this program: ' + name)
    single = w[1] in ('KR2', 'KS2', 'KC2'); stem = '.'.join(w[1:4]) if single else w[2]          # pairs of the older forms stand in one table
    T = tables.Table('single-pairs' if single else '_'.join(stem.split('_')[:3]))
    if stem not in T.pairs: sys.exit('no such module: ' + name)
    G = T.pair(stem)
    names = [m for m, _ in G['modules']]; t = name.replace('GP3F.KL4.', 'GP3F.KG4.')
    found = dict(modules(G, kernel=False) if w[1] in ('QRP', 'QG5') else modules(G, wanted={names.index(t)}, joined=False) if t in names else ())
    if name not in found: sys.exit('no such module: ' + name)
    put(out, name, found[name])

if __name__ == '__main__': main()
