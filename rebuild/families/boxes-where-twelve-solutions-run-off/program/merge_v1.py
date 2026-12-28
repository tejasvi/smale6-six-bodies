"""puts the texts of one box together to one module"""
import os
import re
import sys

S, M, OUT = sys.argv[1:4]


def rd(n):
    return open('%s/%s%s.lean' % (S, M, n)).read()


chs = sorted((f[len(M):-5] for f in os.listdir(S) if re.match(re.escape(M) + r'Ch\d+V1\.lean$', f)), key=lambda f: int(re.search(r'Ch(\d+)V1', f).group(1)))
seps = sorted((f[len(M):-5] for f in os.listdir(S) if re.match(re.escape(M) + r'Sep\d+V1\.lean$', f)), key=lambda f: int(re.search(r'Sep(\d+)V1', f).group(1)))
assert chs and seps
parts = ['RecV1'] + chs + seps + ['V1', 'KbV1']
pfx = re.search(r'namespace (\w+)\.D3PTMT\.', rd('RecV1')).group(1)
own = {'%s.%s%s' % (pfx, M, p) for p in parts}
imps, bodies = ['SPSP4.PTMDec4V1'], []
n4 = 0
for p in parts:
    t = rd(p)
    for i in re.findall(r'^import (\S+)$', t, re.M):
        if i not in own and i not in imps:
            imps.append(i)
    t = re.sub(r'^import \S+\n', '', t, flags=re.M)
    t = re.sub(r'^set_option (autoImplicit|maxRecDepth|maxHeartbeats) \S+\n', '', t, flags=re.M)
    t = re.sub(r'^#print axioms .*\n?', '', t, flags=re.M)
    if p in chs:
        t, k = re.subn(r'(theorem t\d+ : )chunkBC ', r'\1SPSP4.PTMD.chunkBC4 ', t)
        assert k == 1, p
        n4 += k
    if p == 'V1':
        k0 = len(re.findall(r'\bSPSP4\.PTMD\.chunkBC_of_4\b', t))
        t, k1 = re.subn(r'(:= )(t0)\b', r'\1(SPSP4.PTMD.chunkBC_of_4 \2)', t)
        t, k2 = re.subn(r'(@chunkBC_cat .*? c\d+ )(t\d+)\b', r'\1(SPSP4.PTMD.chunkBC_of_4 \2)', t)
        assert k0 == 0 and k1 + k2 == len(chs), (k0, k1, k2, len(chs))
    bodies.append(t.strip('\n'))
ns = '%s.D3PTMT.%s' % (pfx, M)
s = ''.join('import %s\n' % i for i in imps)
s += '\nset_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n' + '\n\n'.join(bodies)
s += '\n\n' + ''.join('#print axioms %s.%s\n' % (ns, x) for x in ('boxOK', 'reg', 'kb_ok'))
with open(OUT, 'x') as f:
    f.write(s)
print('MERGED', M, 'tubes', n4, 'imports', len(imps), 'bytes', len(s))
