"""Reads the certificates in the Lean texts W0AB/T0K/*.lean and prints their solution families as polynomials of degree 4.

A certificate gives a small box in three parameters (centre pc, half widths h, whole numbers at the scale 2^64) and, for the unknowns of
the equations (6 for a single family, 11 for a pair of families that is given by a quadratic equation), complex polynomials X in the three
parameters and distances rR, rI: on the whole box there is a solution within these distances of X (rR for the real, rI for the imaginary part), and Lean has checked it there.
kind F: the first parameter is r = m1 / m2;  kind L: the first parameter is p, the cube root of r."""
import re
import series as S

CM = re.compile(r'^-- ([sp]) (\S+) box((?: -?\d+){6})\s*$')
OK = re.compile(r'^theorem (c\d+)_ok : (checkB|checkC|checkPB) (?:MixTMKits(?:5|W\d+)\.)?K(\d+) (?:MixTMKits(?:5|W\d+)\.)?K(\d+) (?:MixTMKits(?:5|W\d+)\.)?K(\d+) (?:MixTMKits(?:5|W\d+)\.)?K(\d+) \S+ \S+ (p[smp])([13])(L?) (o[smp])([13])(L?) ')
XD = re.compile(r'^noncomputable def (c\d+)_X : List MixTM5\.CT := \1_Xn\.map \(ctN \(pos (\d+) (\d+) (\d+) (\d+)\) (\d+) (\d+)\)\s*$')
ints = lambda s: [int(x) for x in re.findall(r'-?\d+', s)]
MON4 = S.monos(4)


def unpack(N, b, n):
    o = 1 << (b - 1)
    m = (1 << b) - 1
    assert N >> (b * n) == 0, 'digits left over'
    return [((N >> (b * i)) & m) - o for i in range(n)]


def read(text, mod):
    """all certificates of one Lean text: {name: certificate}"""
    R = {}
    cm = None
    cur = {}
    L = text.split('\n')
    i = 0
    while i < len(L):
        l = L[i]
        i += 1
        if l.startswith('-- '):
            m = CM.match(l)
            if m:
                cm = m[1]
                cur = {}
        elif l.startswith('def c'):
            nm, rest = l[4:].split(' : ', 1)
            fld = nm.split('_', 1)[1]
            if fld in ('pc', 'h', 'rR', 'rI', 'A2'):
                cur[fld] = ints(rest.split(':=', 1)[1])
            elif fld == 'Xn':
                s = rest.split(':=', 1)[1]
                while not s.rstrip().endswith(']'):
                    s += L[i]
                    i += 1
                z = ints(s)
                assert len(z) % 2 == 0
                cur['Xn'] = list(zip(z[::2], z[1::2]))
        elif l.startswith('noncomputable def c'):
            m = XD.match(l)
            if m:
                cur['pos'] = tuple(map(int, m.groups()[1:]))
        elif l.startswith('theorem c'):
            m = OK.match(l)
            if not m:
                assert '_ok :' not in l, ('check line of another form', mod, l[:200])
                continue
            nm, chk, gR, gM, cd = m[1], m[2], int(m[3]), int(m[4]), int(m[5])
            assert m[8] == m[11] and m[9] == m[12], l[:200]
            pair = chk == 'checkPB'
            nu = 11 if pair else 6
            assert cm == ('p' if pair else 's'), (mod, nm, cm, chk)
            W, xd, w2, w3, b, sh = cur['pos']
            assert xd == cd and sh == 20 and (w2, w3) == S.WEIGHTS[cd], (mod, nm, cur['pos'], cd)
            assert len(cur['Xn']) == nu == len(cur['rR']) == len(cur['rI']) and len(cur['pc']) == len(cur['h']) == 3, (mod, nm)
            n = len(S.monos(cd))
            R[nm] = dict(mod=mod, name=nm, pair=pair, nu=nu, kind='L' if m[9] else 'F', heavy=m[8], W=W, cfg=(gR, gM, cd), pc=cur['pc'], h=cur['h'],
                         rR=cur['rR'], rI=cur['rI'], X=[(unpack(a, b, n), unpack(c, b, n)) for a, c in cur['Xn']], A2=cur['A2'])
    return R


def envelope(c):
    """the unknowns as series with error bound, as the Lean check builds them"""
    gR, gM, cd = c['cfg']
    Ks = S.kits(c['W'])
    KM, KC, KR = Ks[gM], Ks[cd], Ks[gR]
    out = []
    for j, x in enumerate(c['X']):
        z = tuple(S.PM(S.pack(KC, cs, cd) << 20, 0, sum(map(abs, cs)) << 20) for cs in x)
        out.append(S.caddErr(S.ccast(KR, KM, S.csan(KR, S.ccast(KC, KR, z))), c['rR'][j], c['rI'][j]))
    return KM, out


def polynomials(c):
    """for every unknown: 35 real and 35 imaginary coefficients of degree up to 4 and the distances of the rest (HDP1.KLF.partOK in Lean).
    The rectangle of the first unknown that comes out must be the one printed in the certificate: so the text was read right."""
    KM, E = envelope(c)
    P = []
    for j, z in enumerate(E):
        q = []
        r = []
        for part in z:
            d = S.digits(KM, part)
            cs = [d[t] for t in MON4]
            q.append(cs)
            r.append(S.mag1(KM, S.psub(KM, part, S.mkTM(KM, S.pack(KM, cs, 4), 0))))
        if j == 0 and c['A2']:
            D = [S.digits(KM, part)[0, 0, 0] for part in z]
            w = [S.mag1(KM, S.psub(KM, part, S.pconst(KM, a))) for part, a in zip(z, D)]
            assert D + [KM.S] + w == c['A2'], ('the certificate was not read right', c['mod'], c['name'])
        P.append((q[0], q[1], r[0], r[1]))
    return P
