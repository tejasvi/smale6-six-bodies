#!/usr/bin/env python3
"""write_boxes.py MODULE OUT          the Lean text of one module SLQ.<cover>.<S or P><number>[D], as OUT/SLQ/<cover>/<file>.lean
write_boxes.py --cover COVER OUT   all modules of one cover, one after the other
Reads data/modules.tsv.xz (module, S = single or P = pair, cover, numbers of its records, 1 or 2 files; w or q behind it = another way of making failing radii larger, see single_boxes.cert) and data/covers/<cover>.jsonl.xz (one record a line).
A module with 2 files has its checks in the module without the letter D and its data in the one with D; both are written.
When a C compiler with _BitInt is at hand (gcc 14, clang 16 or later; named by CC, or found), the products run compiled, some twenty times faster; the integers are the same."""
import json, lzma, os, subprocess, sys, tempfile
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); D = os.path.dirname(H) + '/data/'


def compiled(T, E):
    with tempfile.TemporaryDirectory() as t:
        for cc in ([os.environ['CC']] if os.environ.get('CC') else ['gcc', 'cc', 'clang']):
            try: r = subprocess.run([cc, '-O2', '-shared', '-fPIC', '-o', t + '/f.so', H + '/fast_products.c'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode
            except OSError: continue
            if r == 0:
                import fast_products; fast_products.on(t + '/f.so', T, E); return True
    return False


def record(line):
    """one line of a cover -> the record as single_boxes.cert and pair_boxes.cert read it"""
    k, i, name, pc, h, sl, W, orders, x0, y0, rR, rI, xi = json.loads(line); n = 6 if k == 'S' else 11; c = lambda v: [v[2 * a:2 * a + 2] for a in range(len(v) // 2)]; q = c(y0)
    r = dict(id=name, pc=pc, h=h, m3=sl[0], ms=sl[1], W=W, orders=orders); x, y = c(x0), [q[n * a:n * a + n] for a in range(n)]
    r.update(dict(kitW=W, x0=x, y0=y, rR=rR, rI=rI) if k == 'S' else dict(xi=xi, seed=dict(x0=x, y0=y), radii=dict(rR=rR, rI=rI), box=dict(pc60=[0] * 3, h60=[0] * 3))); return (k, i), r


def main():
    a = sys.argv[1:]; whole = a[0] == '--cover'; name, out = a[1:3] if whole else a[:2]
    rows = [l.rstrip('\n').split('\t') for l in lzma.open(D + 'modules.tsv.xz', 'rt')]; name1 = name if whole or name in {q[0] for q in rows} else name[:-1]; rows = [q for q in rows if (q[2] if whole else q[0]) == name1]
    if not rows: sys.exit('no such %s: %s' % ('cover' if whole else 'module', name))
    import taylor_models as T, enclosures as E, slanted_boxes as SL, single_boxes, pair_boxes; compiled(T, E)
    recs = dict(record(l) for l in lzma.open(D + 'covers/' + rows[0][2] + '.jsonl.xz', 'rt'))
    for m, k, cover, numbers, files in rows:
        G = single_boxes if k == 'S' else pair_boxes; cs = [G.cert(recs[k, int(v)], **(dict(way=files[1:]) if files[1:] else {})) for v in numbers.split()]; checks, data = G.texts(cs, m, m); checks = SL.compact(checks, cs[0]['W']); p = out + '/' + m.replace('.', '/'); os.makedirs(os.path.dirname(p), exist_ok=True)
        if files[0] == '1': open(p + '.lean', 'w', encoding='utf-8').write(SL.merge(checks, data, m))
        else: open(p + '.lean', 'w', encoding='utf-8').write(checks); open(p + 'D.lean', 'w', encoding='utf-8').write(data)


main()
