import os, re, sys
src, out = sys.argv[1], sys.argv[2]; MAXB = int(sys.argv[3]) if len(sys.argv) > 3 else 3400000
L = open(src).read().split('\n'); i0 = next(i for i, l in enumerate(L) if l.startswith('namespace S0EAB.')); X = L[i0].split()[1]; assert '.' not in X[6:]
head = L[:i0]; imps = [l for l in head if l.startswith('import ')]; rest = [l for l in head if not l.startswith('import ')]
opens = next(l for l in L[i0 + 1:i0 + 6] if l.startswith('open ')); os.makedirs(os.path.join(out, 'S0EAB'), exist_ok=True); order = []
def put(mod, imports, body):
    t = '\n'.join(imps + ['import %s' % m for m in imports] + rest + body) + '\n'; open(os.path.join(out, *mod.split('.')) + '.lean', 'w').write(t); order.append((mod, len(t), imports))
main, parts, i = [], [], i0
while i < len(L):
    m = re.match(r'namespace (p\d+)$', L[i])
    if not m:
        main.append(L[i]); i += 1; continue
    p = m.group(1); j = i + 1
    while L[j] != 'end ' + p: j += 1
    body = L[i + 1:j]; op = [l for l in body[:4] if l.startswith('open ')]; chunks, cur, sz = [], [], 0
    for l in body:
        if sz > MAXB and l.startswith('theorem '): chunks.append(cur); cur, sz = [], 0
        cur.append(l); sz += len(l) + 1
    chunks.append(cur); prev = None
    for k, c in enumerate(chunks):
        mod = '%s_%s%s' % (X, p, '' if k == 0 else chr(97 + k)); assert k < 25
        put(mod, [prev] if prev else [], ['namespace %s' % X, '', opens, '', 'namespace %s' % p, ''] + (op if k else []) + c + ['end %s' % p, '', 'end %s' % X, '', 'end', '', '#print axioms %s.%s.%s' % (X, p, next((re.match(r'theorem (\S+)', l).group(1) for l in reversed(c) if re.match(r'theorem ([LNMF]\d+_|ex )', l)), next(re.match(r'theorem (\S+)', l).group(1) for l in reversed(c) if l.startswith('theorem ')))), '']); prev = mod
    parts.append(prev); i = j + 1
put(X, parts, main)
for m, n, im in order: print(m, n, ','.join(im) or '-')
