"""make_file.py MODULE OUT            writes one file SmP1.<..>.Box<k>
   make_file.py --folder FOLDER OUT   writes all files of one package folder, for example SmP1.L.P0dn (one chain)

data/folders.tsv: package folder, form of the file, module with the list of operations, chain, boxes in the chain.  data/chains.tsv: settings of each chain.  data/zeros.tsv: start zeros."""
import os, sys, re, json
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.set_int_max_str_digits(0)
DATA = os.path.join(HERE, '..', 'data')
B = 1 << 512


def row_of(name, key):
    for l in open(os.path.join(DATA, name)):
        if l.startswith(key + '\t'): return l.rstrip('\n').split('\t')
    sys.exit('no line for %s in %s' % (key, name))


def chain_of(key):
    """the settings of a chain out of the tables; a chain that continues another one needs a box of that one first"""
    import chain
    _, chart, c0, c1, a0, words, before, _ = row_of('chains.tsv', key); w = dict(x.split('=') for x in words.split(' ') if x != '-'); last = None
    if before.startswith('box:'):
        for l in open(os.path.join(DATA, 'boxes_before.jsonl')):
            d = json.loads(l)
            if d['name'] == before[4:]: last = d
    elif before != '-': last = list(chain_of(before).boxes(10 ** 9))[-1]
    zero = row_of('zeros.tsv', key)[1].split(' ')
    return chain.Chain(chart, 10, 5, zero, c0, c1, a0, slope_limit=w.get('slope_limit') == '1', floor=float(w.get('floor', 0)), floor_all=float(w.get('floor_all', 0)), round_=w.get('round') == '1', wider=w.get('wider') == '1', before=last)


def packed(v):
    """whole numbers with sign, side by side in one number"""
    w = max(8, (max(v).bit_length() + 7) // 8 * 8); return w, int.from_bytes(b''.join(x.to_bytes(w // 8, 'little') for x in v), 'little')
def zz(v): return 2 * v if v >= 0 else -2 * v - 1


def text(form, folder, k, program, b, n, m=10, q=5, ns=8):
    (wp, P), (wy, Y), (wh, H) = (packed(v) for v in ([zz(v) for r in b['Pg'] for v in r], [zz(b['Yg'][c][i][j]) for i in range(n) for j in range(n) for c in range(q + 1)], [x for r in b['H'] for a, d in r for x in (zz(a), d)]))
    space = 'RouteC.%s.B%d' % (folder.replace('.', '_'), k); numbers = lambda v: '[' + ', '.join(map(str, v)) + ']'; timed = 'set_option profiler true in'
    L = ['import ' + program, 'import RC.HOPredDefs', '', '/-! box %d: c~ = %d / 2^128, h = %d / 2^128 (packed data; version 4) -/' % (k, b['cg'], b['hN']), '', 'namespace ' + space, '', 'open RouteC RouteC.' + program.replace('.', '_'), '', 'noncomputable section', '']
    if form == 'deep': L += ['set_option maxRecDepth 10000000', 'set_option maxHeartbeats 0', '']
    L += ['def Pp : Nat := %d' % P, '', 'def Yp : Nat := %d' % Y, '', 'def Hp : Nat := %d' % H, '', 'def r : List Nat := ' + numbers(b['r']), '', 'def K : List Nat := ' + numbers(b['K']), '',
          'def b : HBox := decHBp %d %d %d %d %d %d Pp r %d Yp K' % (n, m, q, B + b['cg'], b['hN'], wp, wy), '', timed, 'theorem box_ok : chkHB %d %d %d prog outs b = true := by decide +kernel' % (n, m, q), '',
          'def H : List (List (List Nat)) := decHp %d %d %d Hp' % (n, ns, wh), '', timed, 'theorem hull_ok : hullBox b %d H = true := by decide +kernel' % ns, '']
    if form == 'pred': L += [timed, 'theorem pred_ok : predBox 7 5 6 %d H = true := by decide +kernel' % ns, '']
    return '\n'.join(L + ['end', '', 'end ' + space, ''])


def files(folder, only=None):
    """number of the box and its text, in the order in which the boxes are made; the files count from the largest c down"""
    _, form, program, key, total = row_of('folders.tsv', folder); total = int(total); c = chain_of(key); up = c.c1 > c.c0; made = 0
    for i, b in enumerate(c.boxes(total if only is None else total - only if up else only + 1)):
        k = total - 1 - i if up else i; made += 1
        if only is None or k == only: yield k, text(form, folder, k, program, b, c.n)
    if only is None and made != total: sys.exit('%s: %d boxes instead of %d' % (folder, made, total))


def main():
    a = sys.argv[1:]; folder, only = (a[1], None) if a[0] == '--folder' else (lambda m: (m[1], int(m[2])))(re.fullmatch(r'(.*)\.Box(\d+)', a[0]) or sys.exit('not a box: ' + a[0]))
    d = os.path.join(a[-1], *folder.split('.')); os.makedirs(d, exist_ok=True)
    for k, t in files(folder, only): open(os.path.join(d, 'Box%d.lean' % k), 'w').write(t)


if __name__ == '__main__': main()
