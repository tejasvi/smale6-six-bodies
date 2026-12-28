import glob, json, os, re, sys
CH = {('false', 'false', 'false'): 'H', ('true', 'false', 'false'): '12', ('false', 'true', 'false'): '13', ('false', 'false', 'true'): '23', ('true', 'true', 'false'): '1213', ('true', 'false', 'true'): '1223', ('false', 'true', 'true'): '1323', ('true', 'true', 'true'): '121323'}
d, tg = sys.argv[1:3]
N = int(sys.argv[3]) if len(sys.argv) > 3 else 8
tag = 'MMU_' + tg
fs = sorted(glob.glob('%s/%s_Q*.lean' % (d, tag)), key=lambda f: int(re.search(r'_Q(\d+)\.lean', f).group(1)))
if not fs:
    print('PAIRSPLIT none'); sys.exit(0)
L, A, imps, ks, nq = [], [], set(), set(), 0
for f in fs:
    t = open(f).read()
    imps |= set(re.findall(r'^import (\S+)', t, re.M))
    for ns, body in re.findall(r'^namespace (\S+)\n(.*?)^end \1$', t, re.S | re.M):
        op = re.search(r'^open .*$', body, re.M).group(0)
        ms = re.findall(r'def (\S+) : MmDisc1\.B1\.PairT := ⟨⟨(\w+), (\w+), (\w+)⟩, (\d+),', body)
        assert ms, f
        light = []
        for q, a, b, c, s in ms:
            k = '%s_%s' % (CH[a, b, c], s); ks.add(k); nq += 1
            data = re.findall(r'^noncomputable def %s_(?:cx|yx|rad) .*$' % re.escape(q), body, re.M)
            assert len(data) == 3, (f, q, len(data))
            light += data + ['theorem %s_w : PTMQ.wpre %s_cx %s_yx %s_rad = true := by decide +kernel' % (q, q, q, q), 'theorem %s_c : PTMQ.WP.C_%s.fast %s_cx %s_yx %s_rad PINX PINXH = true := by decide +kernel' % (q, k, q, q, q)]
            for x in data: body = body.replace(x + '\n', '')
            i = body.index('theorem %s_ok' % q); j = body.index('  tube := by decide +kernel\n', i)
            body = body[:j] + '  tube := by kexact PTMQ.pair_%s PINX_ok PINXH_ok %s_w %s_c\n' % (k, q, q) + body[j + len('  tube := by decide +kernel\n'):]
        L.append((k, len(ms), '\n'.join(['namespace ' + ns, op] + light + ['end ' + ns, '']), [CH[m[1:4]] + '_' + m[4] for m in ms]))
        A.append('namespace %s\n%send %s\n' % (ns, body, ns))
o = ['set_option autoImplicit false', 'set_option maxRecDepth 100000', '']
L.sort(key=lambda x: x[0])
mods, cur, cnt = [], [], 0
VN = [int(m.group(1)) for m in (re.search(r'_V(\d+)[.]lean$', f) for f in glob.glob('%s/%s_V*.lean' % (d, tag))) if m]
V0 = 1000
while any(v >= V0 for v in VN):
    V0 = 10000 if V0 == 1000 else V0 + 10000
xf = '%s/xmod_%s.json' % (d, tg)
XM = json.load(open(xf)) if os.path.exists(xf) else None

def xim(cur):

    if XM is None:
        return ['import %s_X0' % tag]
    return ['import ' + m for m in sorted({XM[re.match(r'namespace \S+[.]n(\d+)\s', x[2]).group(1)] for x in cur}, key=lambda m: int(m.rsplit('_X', 1)[1]))]

def flush():
    global cur, cnt
    if cur:
        nm = '%s_V%d' % (tag, V0 + len(mods))
        open('%s/%s.lean' % (d, nm), 'w').write('\n'.join(['import PTMQ.PF_' + k for k in sorted({k for x in cur for k in x[3]})] + ['import MmDisc1.UnpV1', *xim(cur)] + o + [x[2] for x in cur])); mods.append(nm)
        cur, cnt = [], 0
for x in L:
    cur.append(x); cnt += x[1]
    if cnt >= N: flush()
flush()
old = [os.path.basename(f)[:-5] for f in fs]
for f in fs: os.replace(f, f + '.single')
q0 = '%s_Q0' % tag
open('%s/%s.lean' % (d, q0), 'w').write('\n'.join(['import PTMQ.PT_' + k for k in sorted(ks)] + ['import ' + m for m in mods] + ['import ' + i for i in sorted(imps)] + o + A))
nt, OLD = 0, set(old)
for f in glob.glob('%s/%s_*.lean' % (d, tag)):
    b = os.path.basename(f)[:-5]
    if b in mods or b == q0: continue
    with open(f) as h:
        hd = []
        for l in h:
            if l.startswith('import '): hd.append(l[7:].strip())
            elif l.strip() and not l.startswith(('/-', '--')): break
    if OLD & set(hd):
        t = open(f).read()
        ls, seen = [], False
        for l in t.split('\n'):
            if l.startswith('import ') and l[7:].strip() in old:
                if not seen: ls.append('import ' + q0); seen = True
            else: ls.append(l)
        open(f, 'w').write('\n'.join(ls)); nt += 1
j = '%s/%s.json' % (d, tg)
J = json.load(open(j))
J['modules'] = [m for m in J['modules'] if m not in old and not m.startswith(tag + '_T')] + mods + [q0] + [m for m in J['modules'] if m.startswith(tag + '_T')]
J['pair_check'] = 'PTMQ.pair (ptmq_pair_v1)'
json.dump(J, open(j, 'w'))
print('PAIRSPLIT %d pairs, %d light modules, 1 statement module, forms %s, imports changed in %d modules' % (nq, len(mods), sorted(ks), nt))
