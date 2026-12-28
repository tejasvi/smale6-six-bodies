#!/usr/bin/env python3
import os, re, sys
src, m = sys.argv[1:3]
MARK, PART, LEAST, PAIRS = {'1': ('sd_split_h5_v1.py, npgLeafH5', 400, 800, False), '2': ('sd_split_n1_v1.py, nearLean1b', 400, 800, False), '3': ('sd_split_n1_v2.py, nearLean1b', 400, 800, True), '4': ('sd_split_h5_v2.py, npgLeafH5; tool of nearLean1b', 150, 250, True)}[os.environ['CUT']]
ONLY = sys.argv[3:]
D = src + '/NPGPML'
WB = src
ml = '%s/lists/%s.mods' % (src, m)
mod = lambda x: 'NPGPML.%s%sV1' % (m, x)
OWN = '(?:[a-z]|so|xo)\\d+(?:_\\d+)+'
WORD = re.compile("[A-Za-z_][\\w']*")

def put(p, text):
    open(p + '.part', 'w').write(text)
    os.replace(p + '.part', p)

def split(tag, defs, PART, LEAST):
    f = '%s/%s%sSdV1.lean' % (D, m, tag)
    if not os.path.exists(f):
        print('SDSPLIT_NONE', m + tag, 'no SdV1')
        return 0
    L = open(f).read().split('\n')
    th = [i for i, x in enumerate(L) if x.startswith('theorem ')]
    if len(th) <= LEAST:
        print('SDSPLIT_NONE', m + tag, 'theorems', len(th))
        return 0
    imp = [i for i, x in enumerate(L) if x.startswith('import ')]
    end = [i for i, x in enumerate(L) if x.startswith('end ')]
    pr = [i for i, x in enumerate(L) if x.startswith('#print axioms ')]
    ns = [i for i, x in enumerate(L) if x.startswith('namespace ')]
    op = [i for i, x in enumerate(L) if x.startswith('open ')]
    so = [i for i, x in enumerate(L) if x.startswith('set_option ')]
    assert len(end) == len(ns) == len(op) == 1 and L[end[0]].split()[1] == L[ns[0]].split()[1], 'namespace / end / open'
    N = L[ns[0]].split()[1]
    first, last = (th[0], th[-1])
    assert max(imp) < min(so) and max(so) < ns[0] < op[0] < first and (last < end[0] < min(pr + [len(L)])), 'order of the blocks'
    name = [re.match('theorem (' + OWN + ') : .* := (?:[A-Z]\\w*(?:\\.\\w+)+ \\(by decide \\+kernel\\)|by decide \\+kernel)$', L[i]) for i in th]
    assert all(name), 'a theorem of another form: ' + L[th[[bool(x) for x in name].index(False)]][:200]
    name = [x[1] for x in name]
    S = set(name)
    assert len(S) == len(name)
    assert all((L[i].strip() == '' for i in range(first, end[0]) if i not in set(th))), 'something between the theorems'
    assert all((re.match('(noncomputable def|def|/--) ', L[i]) or L[i].strip() == '' for i in range(op[0] + 1, first))), 'something else among the definitions'
    prn = [L[i].split()[2] for i in pr]
    pset = set(prn)
    assert prn == [y for y in ('%s.%s' % (N, x) for x in name) if y in pset], 'print lines are not theorems of the file in their order'
    assert all((L[i].strip() == '' for i in range(end[0] + 1, len(L)) if i not in set(pr))), 'something after the end'
    assert all((set(WORD.findall(L[i])) & S == {n} for i, n in zip(th, name))), 'a theorem names another one'
    assert not any((set(WORD.findall(L[i])) & S for i in range(op[0] + 1, first))), 'a definition names a theorem'
    opt = [L[i] for i in so]
    K = (len(th) + PART - 1) // PART
    new = {defs: L[:first] + ['end ' + N, '']}
    cut = [len(th) * k // K for k in range(K + 1)] if tag else [min(len(th), k * PART) for k in range(K + 1)]
    for k in range(K):
        a, b = (cut[k], cut[k + 1])
        x = ['import ' + mod(defs), ''] + opt + ['', L[ns[0]], '', L[op[0]], '']
        for i in th[a:b]:
            x += [L[i], '']
        new['%sSd%dP' % (tag, k + 1)] = x + ['end ' + N, ''] + ['#print axioms %s.%s' % (N, n) for n in name[a:b] if '%s.%s' % (N, n) in pset] + ['']
    thin = '\n'.join(['import ' + mod('%sSd%dP' % (tag, k + 1)) for k in range(K)] + ['', '/-! the parts of the summary module (%s): definitions in %s, %d theorems in %d parts -/' % (MARK, mod(defs), len(th), K), ''])
    put('%s/lists/%s.%sSdV1.unsplit' % (src, m, tag), '\n'.join(L))
    for q, x in new.items():
        put('%s/%s%sV1.lean' % (D, m, q), '\n'.join(x))
    rd = lambda q: [x for x in open('%s/%s%sV1.lean' % (D, m, q)).read().split('\n') if x.strip()]
    d = rd(defs)
    back = d[:-1]
    pb = []
    for k in range(K):
        x = rd('%sSd%dP' % (tag, k + 1))
        back += [y for y in x if y.startswith('theorem ')]
        pb += [y for y in x if y.startswith('#print axioms ')]
    assert back + ['end ' + N] + pb == [x for x in L if x.strip()], 'the parts are not the original'
    if ONLY:
        put('%s/lists/%s.%sSdV1.thin' % (src, m, tag), thin)
    else:
        put(f, thin)
    print('SDSPLIT', m + tag, 'theorems', len(th), 'parts', K)
    return K
rows = [(int(x.split()[0]), x.split()[1]) for x in open(ml) if x.strip()]
n0 = len(rows)
pairs = sorted((x[len(mod('')) - 2:-4] for _, x in rows if re.fullmatch(re.escape(mod('')[:-2]) + 'Ob\\d+SdV1', x)), key=lambda t: int(t[2:]))
if not ONLY:
    K = split('', 'SdD', PART, LEAST)
    if K:
        s = [l for l, x in rows if x == mod('Sd')]
        assert len(s) == 1
        s = s[0]
        assert [x for l, x in rows if l == s] == [mod('Sd')], 'level of SdV1 not alone'
        out = []
        for l, x in rows:
            if x == mod('Sd'):
                out += [(s, mod('SdD'))] + [(s + 1, mod('Sd%dP' % (k + 1))) for k in range(K)] + [(s + 2, x)]
            else:
                out.append((l + 2 if l > s else l, x))
        rows = out
got = {t: split(t, t + 'Sd0P', 100, 60) for t in ONLY or (pairs if PAIRS else [])}
assert all((t in pairs for t in got)), 'no such pair'
if any(got.values()):
    s = {l for l, x in rows if x in {mod(t + 'Sd') for t in pairs}}
    assert len(s) == 1, 'pair summary modules at several levels'
    s = s.pop()
    big = [t for t in pairs if got.get(t)]
    low = [(l, x) for l, x in rows if l < s]
    high = [(l + 2, x) for l, x in rows if l > s]
    same = [(s + 1, x) for l, x in rows if l == s and x not in {mod(t + 'Sd') for t in pairs}]
    top = [r for r in same if not r[1].startswith('NKW2.')]
    rows = low + [(s, mod(t + 'Sd0P')) for t in big] + top + [(s + 1, mod('%sSd%dP' % (t, k + 1))) for t in big for k in range(got[t])] + [(s + 2, mod(t + 'Sd')) for t in pairs] + [r for r in same if r not in top] + high
if len(rows) > n0:
    at = {x: i for i, (_, x) in enumerate(rows)}
    lev = {x: l for l, x in rows}
    assert len(at) == len(rows)
    thin = {mod(t + 'Sd') for t in ONLY if got.get(t)}
    for x in at:
        p = '%s/%s.lean' % (WB if x.startswith('NKW2.') else src, x.replace('.', '/'))
        p = '%s/lists/%s.%s.thin' % (src, m, x[len(mod('')) - 2:]) if x in thin else p
        assert os.path.exists(p), 'no source ' + p
        for y in open(p):
            if y.startswith('import ') and y.split()[1] in at:
                assert at[y.split()[1]] < at[x] and lev[y.split()[1]] < lev[x], 'order: %s needs %s' % (x, y.split()[1])
            elif not y.startswith('import ') and y.strip():
                break
    put(ml, ''.join(('%d\t%s\n' % r for r in rows)))
print('SDSPLIT_DONE', m, 'modules', n0, '->', len(rows))
