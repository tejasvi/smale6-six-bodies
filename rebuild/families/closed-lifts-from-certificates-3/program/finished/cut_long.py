#!/usr/bin/env python3
import sys, os, re, hashlib
FD, OD, LIM = sys.argv[1], sys.argv[2], float(sys.argv[3]); W6 = dict(ang=8.0, up=4.3, ph=1.1, m=0.4, node=0.3)
START = re.compile(r'^(set_option maxHeartbeats 0 in$|noncomputable def |theorem |/-- |end |#print )'); NAME = re.compile(r'^(?:noncomputable def|theorem) ([A-Za-z_]+?)(\d*)(?:_[A-Za-z0-9_]*)?(?= )')

def cost(t):
    e = 0.0
    for x in t.split('\n'):
        if x.startswith('noncomputable def z'):
            if re.match(r'noncomputable def z\d+_a\d* ', x): n = max(1, x.count('{ rg := ')); e += (1.5 if '.a (' in x[:120] else 6.0) * n
            elif '_pc ' in x[:40]: e += 6.
        elif re.match(r'noncomputable def p\d+_t', x): e += 13. + sum(W6[k] * x.count('(.%s ' % k) for k in W6)
        elif x.startswith('noncomputable def o') and re.match(r'noncomputable def o\d+_a\d+ ', x): e += 4. if '.m ' in x[:60] else 27.
    return e

def one(mod):
    pk, g = mod.split('.'); L = open('%s/%s/%s.lean' % (FD, pk, g)).read().split('\n'); ns = [i for i, x in enumerate(L) if x.startswith('namespace ')]; assert len(ns) == 1, (mod, 'lifts', len(ns)); a = ns[0]; assert L[a + 1].startswith('open '); np_ = pk.replace('SMKF', 'SMKS'); assert np_ != pk
    head, body = L[:a], L[a + 2:]; k = next(i for i, x in enumerate(head) if x.startswith('/-! ')); im = [x for x in head[:k] if x.startswith('import ')]; op = [x for x in head[:k] if x.startswith('set_option ')]; ck = head[k + 1:]
    cmds, cur = [], []
    for x in body:
        if START.match(x) and not (cur and (cur[-1] == 'set_option maxHeartbeats 0 in' or cur[-1].startswith('/-- '))):
            if cur: cmds.append(cur)
            cur = [x]
        elif x == '' and cur and cur[-1] != '': cmds.append(cur); cur = []
        elif x != '': assert cur, (mod, x[:80]); cur.append(x)
    if cur: cmds.append(cur)
    key = {}; order = []; last = []; cenx = None; cenk = set()
    for c in cmds:
        x = next(y for y in c if y != 'set_option maxHeartbeats 0 in' and not y.startswith('/-- ')); m = NAME.match(x); nm = m and m[1] + m[2]
        if re.match(r'noncomputable def cen_(X|wR|wI) :', x): cenx = (cenx or []) + c; continue
        if x.startswith(('theorem cen_ok ', 'theorem cen_wok ', 'theorem cen_wle ')) or x.startswith('theorem hT ') or x.startswith('theorem kill ') or x.startswith('end ') or x.startswith('#print '): last.append(c); continue
        assert m and m[1] in ('z', 'p', 'o', 'c') and m[2] != '', (mod, x[:100])
        if m[1] == 'c': nm = 'cen'; cenk |= {'p' + i for i in re.findall(r'\bp(\d+)_', '\n'.join(c))}
        elif m[1] == 'p' and re.search(r'(?<![\w.])c\d+(_\w+)?\b', '\n'.join(c[-1:])) and 'theorem p' in x: cenk.add(nm)
        if nm not in key: key[nm] = []; order.append(nm)
        key[nm].append(c)
    assert cenx is not None and len(last) in (4, 5, 6, 7), (mod, len(last), [c[0][:40] for c in last])
    if 'cen' in key:
        al = [n for n in order if n == 'cen' or n in cenk]; pos = {id(c): i for i, c in enumerate(cmds)}; cs = sorted((c for n in al for c in key[n]), key=lambda c: pos[id(c)]); order = [n for n in order if n not in al] + ['cen']; key['cen'] = cs
    tx = {n: '\n'.join('\n'.join(c) for c in key[n]) for n in order}; est = {n: cost(tx[n]) for n in order}; tot = sum(est.values()); npt = max(2, int(-(-tot // LIM))); parts, cu, cc = [], [], 0.0
    for n in order:
        if cu and cc + est[n] / 2 > tot / npt and len(parts) < npt - 1: parts.append(cu); cu, cc = [], 0.0
        cu.append(n); cc += est[n]
    parts.append(cu); od = '%s/%s' % (OD, np_); os.makedirs(od, exist_ok=True); names = []; sums = []; R = lambda t: t.replace(pk + '.', np_ + '.').replace('ckp_', 'ckpS_')
    def put(n, t): fd = os.open('%s/%s.lean' % (od, n), os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644); b = t.encode(); os.write(fd, b); os.close(fd); sums.append((hashlib.sha256(b).hexdigest(), '%s/%s.lean' % (np_, n)))
    for j, p in enumerate(parts):
        n = '%sP%02d' % (g, j + 1); names.append(n); cx = 'cen_X%d' % (j + 1); d = '/-! %s.%s: pieces %s of the lift of %s.%s (split_long_v1.py, minkLb; input 3). Standard axioms only. -/' % (np_, n, ', '.join(p), np_, g); need = '\n'.join(tx[q] for q in p)
        t = '\n'.join(im + [''] + op + ['', d, ''] + [L[a], L[a + 1], ''] + cenx + [''] + sum(([tx[q], ''] for q in p), []) + ['end ' + L[a].split()[1], '']); put(n, R(re.sub(r'\bcen_(X|wR|wI)\b', lambda m: 'cen_%s%d' % (m[1], j + 1), t)))
    d = head[k] + '\n/-! split_long_v1.py: the pieces stand in %s -/' % ', '.join('%s.%s' % (np_, n) for n in names)
    t = '\n'.join(im + ['import %s.%s' % (np_, n) for n in names] + [''] + op + ['', d] + ck + [L[a], L[a + 1], ''] + cenx + sum((['\n'.join(c), ''] for c in last), [])); put(g, R(t))
    with open(od + '/SOURCES_S.sha256', 'a') as f: f.write(''.join('%s  %s\n' % s for s in sums))
    print('\t'.join(map(str, (np_ + '.' + g, len(parts), round(max(sum(est[n] for n in p) for p in parts)), len(order), round(tot))))); return names

if __name__ == '__main__':
    for m in sys.argv[4:]:
        try: one(m)
        except AssertionError as e: print('BAD\t%s\t%s' % (m, str(e)[:200]))
