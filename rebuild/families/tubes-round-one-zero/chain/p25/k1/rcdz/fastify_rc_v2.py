import hashlib, os, re, sys
S, D, B = sys.argv[1:4]; bad = {tuple(l.rstrip('\n').split('\t')[:2]) for l in open(B)}; n = nd = 0
for c in (sys.argv[4:] or sorted(os.listdir(S))):
    if not c.startswith('RCDC') or not os.path.exists(S + '/' + c + '/ROWS_FORM.tsv'): continue
    e = 'RCDZ' + c[4:]; o = D + '/' + e
    if os.path.exists(o): continue
    R = [l.rstrip('\n').split('\t') for l in open('%s/%s/man.tsv' % (S, c))]; drop = {}
    for w in R[1:]:
        t = w[2][:-5] if w[2].endswith('_data') else w[2]
        if (w[0], w[1]) in bad or (t, w[1]) in bad: drop[w[4][:-5]] = w
    keep = {}
    for w in R[1:]: keep.setdefault(w[5].split('.')[1], []).append(w[4][:-5] not in drop)
    t = o + '.part'; os.makedirs(t); sums = []
    for f in sorted(os.listdir(S + '/' + c)):
        if not f.endswith('.lean') or not any(keep[f[:-5]]): continue
        x = open(S + '/' + c + '/' + f).read()
        for k in drop:
            i = x.find('namespace %s\n' % k)
            if i < 0: continue
            j = x.index('\nend %s\n' % k, i) + len('\nend %s\n' % k); x = x[:i] + x[j:]; assert x.count('#print axioms %s.kill' % k) == 1; x = x.replace('#print axioms %s.kill\n' % k, '')
        assert not any(k + '.' in x or 'namespace %s\n' % k in x for k in drop) and x.count('import SMJ.CenV1') == 1, (c, f)
        x = x.replace(c + '.', e + '.').replace('import SMJ.CenV1', 'import SMJ.FastV1').replace(' := by decide +kernel', ' := by fast_decide').replace('SMK1.TJE.keDZ.chk K5 K5_lok', 'CFD9.dChk K5 K5_lok').replace('(SMK1.TJE.keDZ.path ', '(CFD9.LeafD.path ').replace('SMK1.TJE.partE_one SMK1.TJE.keDZ ', 'SMK1.TJE.partDZ_one ')
        assert c + '.' not in x and 'decide +kernel' not in x and x.count('#print axioms') == sum(keep[f[:-5]]) == len(re.findall(r'^namespace RCDZ', x, re.M)), (c, f)
        need = {w[3] for w in R[1:] if w[5].split('.')[1] == f[:-5] and w[4][:-5] not in drop}
        x = '\n'.join(l for l in x.split('\n') if not (l.startswith('import MixTMCensus') and l.split()[1] not in need)); assert all('import %s\n' % m in x for m in need), (c, f)
        sums.append((hashlib.sha256(x.encode()).hexdigest(), f)); open(t + '/' + f, 'w').write(x)
    dn = {k + '.kill' for k in drop}
    for f, k in (('man.tsv', 4), ('ROWS_FORM.tsv', 1)):
        L = [l for l in open('%s/%s/%s' % (S, c, f))]; open(t + '/' + f, 'w').write(''.join([L[0]] + [l.replace(c + '.', e + '.') for l in L[1:] if l.split('\t')[k] not in dn]))
    cm = {l.split('\t')[3] for l in open(t + '/man.tsv')}; L = open('%s/%s/CENSUS.tsv' % (S, c)).readlines(); open(t + '/CENSUS.tsv', 'w').write(''.join([L[0]] + [l for l in L[1:] if l.split('\t')[0] in cm]))
    open(t + '/DROPPED.tsv', 'w').write(''.join('\t'.join(w[:3]) + '\n' for w in drop.values())); open(t + '/SOURCES.sha256', 'w').write(''.join('%s  %s\n' % s for s in sums)); os.rename(t, o); n += 1; nd += len(drop)
print('chunks', n, 'lifts dropped', nd)
