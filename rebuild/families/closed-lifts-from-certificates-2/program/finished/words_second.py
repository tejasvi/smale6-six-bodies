#!/usr/bin/env python3
"""words_second.py: another word for some of the computed proofs of a text (`fastk` in place of `fast_decide`) and the import lines that the word needs. Statements and names stay. Four editions, as they were used one after the other:
edition 1: the tests mxChk; edition 2: also dChk and dChkF; edition 3: also contB and checkE, with one more import; edition 4: the same tests, and the import line stands in every text.
An edition of several digits means these passes one after the other; 0 means none."""
import re


def edition1(s):
    if 'mxChk' in s and 'import CSPK.CoreKit1' not in s:
        L = s.split('\n'); c = 0
        for i, x in enumerate(L):
            if 'mxChk' in x and x.endswith(':= by fast_decide'): L[i] = x[:-len('fast_decide')] + 'fastk'; c += 1
        if c: j = max(i for i, x in enumerate(L) if x.startswith('import ')); L.insert(j + 1, 'import CSPK.CoreKit1'); s = '\n'.join(L)
    return (s,)


CE = False
def edition2(s):
    n = e = 0; o = []
    for l in s.split('\n'):
        r = l.rstrip()
        if l.startswith('theorem') and r.endswith('by fast_decide'):
            if 'CFEM.mxChkM ' in l or 'CFEL.mxChk ' in l or 'CFD9.dChk ' in l or 'CFDF4.dChkF ' in l: l = r[:-len('by fast_decide')] + 'by fastk'; n += 1
            elif CE and re.match(r'theorem \S+ : checkE K12 K7 K8 K4 ', l): l = r[:-len('by fast_decide')] + 'by ce_fast'; e += 1
        o.append(l)
    s = '\n'.join(o)
    def imp(s, m):
        if '\nimport ' + m + '\n' in s: return s
        i = [x for x in re.finditer(r'^import .*$', s, re.M)][-1].end(); return s[:i] + '\nimport ' + m + s[i:]
    if n or 'by fastk' in s: s = imp(s, 'CSPK.CoreKit1')
    if e: s = imp(s, 'P1FK.CertEV1')
    return s, n, e


W = ('CFEM.mxChkM ', 'CFEL.mxChk ', 'CFD9.dChk ', 'CFDF4.dChkF ', 'contB ', 'checkE ')
def edition3(s):
    n = 0; o = []
    for l in s.split('\n'):
        r = l.rstrip()
        if l.startswith('theorem') and r.endswith('by fast_decide') and any(w in l for w in W): l = r[:-len('by fast_decide')] + 'by fastk'; n += 1
        o.append(l)
    s = '\n'.join(o)
    def imp(s, m):
        if '\nimport ' + m + '\n' in s: return s
        i = [x for x in re.finditer(r'^import .*$', s, re.M)][-1].end(); return s[:i] + '\nimport ' + m + s[i:]
    if n or 'by fastk' in s: s = imp(s, 'CSPK.CoreKit1'); s = imp(s, 'PLK.RunV1')
    return s, n


TESTS = re.compile(r'^theorem .*(CFD9\.dChk |CFDF4\.dChkF |mxChk|contB |checkE )')


def edition4(s):
    L = s.split('\n')
    if 'import PLK.RunV1' in L: return (s,)
    last = max(i for i, l in enumerate(L) if l.startswith('import ')); R = []
    for i, l in enumerate(L):
        R.append(re.sub(r'by fast_decide$', 'by fastk', l) if TESTS.search(l) else l)
        if i == last: R.append('import PLK.RunV1')
    return ('\n'.join(R),)


def words(s, edition):
    for e in edition: s = s if e == '0' else {'1': edition1, '2': edition2, '3': edition3, '4': edition4}[e](s)[0]
    return s
