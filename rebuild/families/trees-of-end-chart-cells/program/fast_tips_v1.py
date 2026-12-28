import re, sys, os
O = sys.argv[1]; n = m = k = s = 0
def bal(t, i):
    d = 0
    for j in range(i, len(t)):
        d += (t[j] == '(') - (t[j] == ')')
        if d == 0: return t[i + 1:j], j + 1
    raise ValueError
def strip(t):
    t = t.replace('import WQPF.FastTreeHPBV1\n', '')
    t = re.sub(r'(?m)^(theorem chk_ok : chk \(GFS [\w.]+\) tree root = true := ).*$', r'\1', t)
    return re.sub(r'(?m)^(theorem c\d+ : chk \(GFS [\w.]+\) t\d+ b\d+ = true := ).*$', r'\1', t)
for f in sys.argv[2:]:
    t = open(f).read(); out = []; a = 0
    if 'import WQPF.FastTreeHPBV1' in t: s += 1; continue
    for l in t.split('\n'):
        if l.startswith('theorem chk_ok : chk ('):
            i = l.index('chk (') + 4; g, j = bal(l, i); assert g.startswith('GFS ') and ' ' not in g[4:] and l[j:] == ' tree root = true := by decide +kernel', (f, l[:160]); l = l[:j] + ' tree root = true := WQPF.chkH_fast %s tree root (by decide +kernel)' % g[4:]; m += 1; a += 1
        elif re.match(r'theorem c\d+ : chk \(', l):
            i = l.index('chk (') + 4; g, j = bal(l, i); q = re.match(r' (t\d+) (b\d+) = true := chk_(cut|brg|sep) \(', l[j:]); assert g.startswith('GFS ') and ' ' not in g[4:] and q and l.endswith(' rfl rfl (by decide +kernel)'), (f, l[:160])
            if q.group(3) != 'sep': l = l[:-len('(by decide +kernel)')] + '(WQPF.%sH_fast %s _ _ _ _ _ (by decide +kernel))' % (q.group(3), g[4:]); k += 1; a += 1
        out.append(l)
    u = 'import WQPF.FastTreeHPBV1\n' + '\n'.join(out)
    assert a or 'chk (' not in t, f; assert strip(u) == strip(t), f
    os.makedirs(O, exist_ok=True); p = os.path.join(O, os.path.basename(f)); open(p + '.part', 'w').write(u); os.replace(p + '.part', p); n += 1
print('files', n, 'sub-trees', m, 'top nodes', k, 'already fast', s)
