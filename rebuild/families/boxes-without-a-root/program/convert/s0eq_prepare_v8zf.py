import glob, os, re, shutil, sys
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import s0eq_lib_v8zfq as Q
src, out = sys.argv[1], sys.argv[2]; Q.CAP = int(float(sys.argv[3]) * 8192) if len(sys.argv) > 3 else 8 * 8192; pr = int(sys.argv[4]) if len(sys.argv) > 4 else 8; PART = int(float(sys.argv[5]) * 8192) if len(sys.argv) > 5 else 1500 * 8192
def last(lines): return next(re.match(r'theorem (\S+)', l).group(1) for l in reversed(lines) if l.startswith('theorem '))
def one(f):
    x = os.path.basename(f)[:-5]; st = {}; mods = []
    try:
        L = open(f).read().split('\n'); i0 = next(i for i, l in enumerate(L) if l.startswith('namespace S0EAB.')); X = L[i0].split()[1]; assert X == 'S0EAB.' + x, X; i1 = L.index('end ' + X); hd = L[:i0]
        rest = [l for l in hd if not l.startswith('import ')]; imp = ['import S0EA.LeafV1', 'import S0EL.LightV3', 'import S0EQ.RunV1', 'import S0EZ.TabRunV1'] + (['import NPCG2O.SmallRV1'] if any('(LEx.sr 0x' in l for l in L) else []) + (['import NPCG2O.DetRV1'] if any('(LEx.dt 0x' in l for l in L) else []) + (['import NPCP1T.SmallHV1'] if any('(NPCP1T.LHEx.dh 0x' in l for l in L) else []) + (['import NPCP1T.SmallHV2'] if any('(NPCP1T.LHEx.dx 0x' in l for l in L) else []) + (['import NPCP1T.FirstV2'] if any('NPCP1T.leafF' in l for l in L) else []) + (['import Q11HQ.LeafV1'] if any('Q11HQ.leafQ' in l for l in L) else []) + (['import Q11HQ.RelLeafDV2'] if any('Q11HQ.leafHR3' in l for l in L) else []) + (['import Q11HQ.HoelWV1'] if any('Q11HQ.leafHW' in l for l in L) else []) + (['import Q11HQ.RelLeafEV2'] if any('Q11HQ.leafHR0' in l for l in L) else []) + (['import Q11HQ.HoelWV2'] if any('Q11HQ.leafHX' in l for l in L) else []) + (['import Q11HQ.RelLeafFV2'] if any('Q11HQ.leafHRF' in l for l in L) else []) + (['import NPCP1T.MidQV1'] if any('NPCP1T.leafQ ' in l for l in L) else []) + (['import S0EY.KapV1'] if any('S0EY.tab_of_affw' in l[:200] for l in L if l.startswith('theorem tab')) else [])
        def put(mod, im, lines):
            p = os.path.join(out, *mod.split('.')) + '.lean'; open(p, 'w').write('\n'.join(imp + ['import ' + m for m in im] + rest + lines) + '\n'); mods.append((mod, im))
        def cells(mod, ns, L1, pre, post):
            b, r, e = Q.cell(L1, st); op = [l for l in L1[:6] if l.startswith('open ')]; o = ['namespace ' + n for n in ns]; c = ['end ' + n for n in reversed(ns)] + ['', 'end', '']; full = '.'.join(ns)
            if sum(z for _, z in r) <= PART: put(mod, [], o[:1] + pre + o[1:] + b + [l for l, _ in r] + e + c + ['#print axioms %s.ex' % full]); return mod
            put(mod + '_b', [], o[:1] + pre + o[1:] + b + c + ['#print axioms %s.%s' % (full, last(b))]); bins, cur, sz = [], [], 0
            for l, z in r:
                if cur and sz + z > PART: bins.append(cur); cur, sz = [], 0
                cur.append(l); sz += z
            bins.append(cur); nm = ['%s_r%d' % (mod, i + 1) for i in range(len(bins))]; st['runs'] = st.get('runs', 0) + len(bins)
            for m, q in zip(nm, bins): put(m, [mod + '_b'], o[:1] + pre + o[1:] + op + q + c + ['#print axioms %s.%s' % (full, last(q))])
            put(mod, nm, o[:1] + pre + o[1:] + op + e + c + ['#print axioms %s.ex' % full]); return mod
        body = L[i0 + 1:i1]
        if any(re.match(r'namespace p\d+$', l) for l in body):
            opens = [next(l for l in body[:6] if l.startswith('open '))]; main, parts, i = [], [], 0
            while i < len(body):
                m = re.match(r'namespace (p\d+)$', body[i])
                if not m: main.append(body[i]); i += 1; continue
                j = body.index('end ' + m.group(1), i); parts.append(cells('%s_%s' % (X, m.group(1)), [X, m.group(1)], body[i + 1:j], opens, None)); i = j + 1
            put(X, parts, ['namespace ' + X] + main + ['end ' + X, '', 'end', '', '#print axioms %s.ex' % X])
        else: cells(X, [X], body, [], None)
        return x, mods, 'S0EQ ' + ' '.join('%s %d' % z for z in st.items())
    except Exception as e: return x, None, type(e).__name__ + ' ' + str(e)[:200]
if __name__ == '__main__':
    for d in ('S0EAB', 'CSFRB'): os.makedirs(os.path.join(out, d), exist_ok=True)
    G = {}
    with Pool(pr) as P:
        for x, m, s in P.imap_unordered(one, sorted(glob.glob(src + '/S0EAB/*.lean')), chunksize=1):
            if m is None: print('BAD', x, s, flush=True); continue
            G.update(m); print(x, s, flush=True)
    ph = {}
    def phase(m):
        if m not in ph: ph[m] = 1 + max([phase(k) for k in G[m] if k in G], default=0)
        return ph[m]
    for m in G: phase(m)
    top = max([2] + list(ph.values())) + 1
    for f in sorted(glob.glob(src + '/CSFRB/*.lean')): shutil.copy(f, out + '/CSFRB/'); ph['CSFRB.' + os.path.basename(f)[:-5]] = top
    open(out + '/PHASES.tsv', 'w').write(''.join('%d\t%s\n' % (p, m) for m, p in sorted(ph.items(), key=lambda z: (z[1], z[0])))); n = {}
    for p in ph.values(): n[p] = n.get(p, 0) + 1
    print('modules', len(ph), n)
