import importlib.util
import json
import os
import sys
import time
sys.dont_write_bytecode = True
sys.setrecursionlimit(1000000)
sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))

def load(name):
    sp = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + '.py'))
    m = importlib.util.module_from_spec(sp)
    sp.loader.exec_module(m)
    return m

def main():
    t0 = time.time()
    dataf, src, mod, scratch = sys.argv[1:5]
    d = json.load(open(dataf))
    assert d['tool'] == 'mx_data_v1', d['tool']
    V = load('mx_data_v3')
    E5, Fr = (V.E5, V.Fr)
    cell = tuple((Fr(x) for x in d['box']))
    kap = V.E5_pairs(cell)
    assert kap == d['tie']['kap'] and [E5._TC[0], E5._TC[1], E5._TC2[0], E5._TC2[1]] == [d['tie'][k] for k in ('L', 'D', 'L2', 'D2')], 'tie constants differ'
    W, tags = (d['whole'], [V.KEYS.index(r['key']) for r in d['whole']])
    trees = {int(p): t for p, t in d['trees'].items()}
    res = {('L', int(p), i): r for p in d['leaves'] for i, r in enumerate(d['leaves'][p])}
    S = {a: frozenset(d['masks'].get(str(a), range(7))) for a in range(5)}
    bits = {a: sum((1 << c for c in S[a])) for a in S}

    def slots(H):
        cons = set()
        for p in H:
            for h in H[p]:
                for w, t in zip(W, tags):
                    cons.add(frozenset((mb for ma, mb in E5.pair_alts_v(w['rect'], h, t, 1, 0, 0, kap) if bits[t] & ma == ma)))
            for q in H:
                if p < q:
                    for a in H[p]:
                        for b in H[q]:
                            cons.add(frozenset((ma | mb for ma, mb in E5.pair_alts_v(a, b, 1, 1, 0, 0, kap))))
        for G in sorted(range(1, 128), key=lambda s: (bin(s).count('1'), s)):
            if all((any((G & m == m for m in al)) for al in cons)):
                return [c for c in range(7) if G >> c & 1]
        return None

    def hulls(p, dep):
        return [V.hull([r for i in V.tree_leaves(n) for r in V.rects_of(res['L', p, i])]) for n in V.tree_nodes(trees[p], dep)]
    for dep in range(0, 7):
        H = {p: hulls(p, dep) for p in trees}
        G = slots(H)
        if G is not None:
            break
    else:
        raise SystemExit('NO HULLS up to depth 6')
    SX = frozenset(G)
    assert all((E5.pairMv(w['rect'], h, t, 1, kap, S[t], SX) is not None for p in H for h in H[p] for w, t in zip(W, tags)))
    assert all((E5.pairMv(a, b, 1, 1, kap, SX, SX) is not None for p in H for q in H if p < q for a in H[p] for b in H[q]))
    print('HULLS', d['cell'], 'depth', dep, 'per class', {p: len(H[p]) for p in H}, 'slots', G, 'secs %.0f' % (time.time() - t0), flush=True)
    d['masksub'], d['hulls'] = (G, {str(p): H[p] for p in H})
    slim = {k: d[k] for k in ('cell', 'slot', 'box', 'pairs', 'trees', 'masks', 'masksub', 'hulls', 'tie', 'u4')}
    slim['whole'] = [{'key': r['key'], 'idx': r['idx']} for r in W]
    slim['leaves'] = {p: [{'kind': r['kind'], 'tag': r['tag'], 'box': r['box']} for r in d['leaves'][p]] for p in d['leaves']}
    os.makedirs(scratch, exist_ok=True)
    sf = os.path.join(scratch, d['cell'] + '_hull.json')
    json.dump(slim, open(sf, 'w'))
    X = load('mx_text_v3')
    X.single_lines = lambda *a, **k: []
    X.pair_lines = lambda *a, **k: []
    for p in slim['leaves']:
        for r in slim['leaves'][p]:
            if r['kind'] == 'S':
                r['S'] = [None, None]
    json.dump(slim, open(sf, 'w'))
    sys.argv = ['mx_text_v3.py', sf, os.path.join(scratch, 'txt'), mod]
    X.main()
    A, B = (os.path.join(scratch, 'txt', *mod.split('.')), os.path.join(src, *mod.split('.')))
    os.makedirs(B, exist_ok=True)
    mf = os.path.join(B, 'MODULES.txt')
    old = open(mf).read().split() if os.path.exists(mf) else open(os.path.join(A, 'MODULES.txt')).read().split()
    new = [m for m in old if m.split('.')[-1] not in ('K', 'Piece')]
    assert new == [m for m in open(os.path.join(A, 'MODULES.txt')).read().split() if m.split('.')[-1] not in ('K', 'Piece')], 'module names differ from the built ones'
    po = os.path.join(B, 'Piece.lean')
    if os.path.exists(po) and (not os.path.exists(os.path.join(B, 'Piece_old.txt'))):
        os.rename(po, os.path.join(B, 'Piece_old.txt'))
    for n in ('K.lean', 'Piece.lean'):
        with open(os.path.join(B, n), 'w') as f:
            f.write(open(os.path.join(A, n)).read())
    with open(mf, 'w') as f:
        f.write('\n'.join(new + [mod + '.K', mod + '.Piece']) + '\n')
    print('WRITTEN', mod, 'K and Piece, modules', len(new) + 2, 'secs %.0f' % (time.time() - t0), flush=True)
if __name__ == '__main__':
    main()
