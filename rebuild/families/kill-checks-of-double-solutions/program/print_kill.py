#!/usr/bin/env python3
"""print_kill.py MODULE CERTS FORMS TREES OUTFILE: writes the Lean text of one file GKK.<group>.P<j>.
CERTS: the certificates of the file, one JSON line each (certmaker); FORMS: number TAB form, in the same order; TREES: the lines of killtree for them.
Every certificate gives its data (pc h rR rI Xn X: box, radii, packed centre polynomials), the 11 polynomials and the tree that killtree found, and one kernel check  killF .. = true."""
import sys, json, re
W3 = {0: (2, 3), 1: (3, 5), 2: (9, 13), 3: (19, 25), 4: (22, 36), 5: (41, 57), 6: (51, 71), 7: (78, 100), 8: (92, 118), 9: (114, 162), 10: (166, 196), 11: (221, 255), 12: (221, 261)}
nm3 = lambda D: (D + 1) * (D + 2) * (D + 3) // 6
lit = lambda v: str(v) if v >= 0 else '(%d)' % v
ll = lambda c: '[' + ', '.join(map(lit, c)) + ']'
def packN(D, c, b):
    n = nm3(D); c = list(c) + [0] * (n - len(c)); o = 1 << (b - 1); return sum((x + o) << (b * i) for i, x in enumerate(c))
width = lambda cs: max(abs(x) for c in cs for x in c).bit_length() + 2
def cps(p):
    out = []
    for q in p.rstrip(';').split(';'):
        m = re.match(r'\s*\[(.*?)\] \[(.*?)\] (\d+) (\d+)$', q.rstrip()); fx = lambda s: '[' + ', '.join(lit(int(x)) for x in s.split(',')) + ']'; out.append('⟨%s, %s, %s, %s⟩' % (fx(m.group(1)), fx(m.group(2)), m.group(3), m.group(4)))
    assert len(out) == 11; return '[' + ', '.join(out) + ']'
FIRST = re.compile(r'c[0-9]+_k[0-9]_[0-9]_g0')          # the groups of the first edition; the head comment, which belongs to the text, names it
def text(m, C, F, T):
    g = m.split('.')[1]; s = []
    for (i, fo), c, t in zip(F, C, T):
        h, p, t = t.rstrip('\n').split('|'); w = h.split()
        if w[0] != 'OK' or w[2] != fo: raise SystemExit('%s: no tree for certificate %d' % (m, i))
        dg = int(w[3]); gR, gM, cd, yd = c['cfg']; bx = width([z for x in c['X'] for z in x]); n = 'c%d' % i
        s.append('noncomputable def %s_pc : List Int := %s\nnoncomputable def %s_h : List Int := %s\nnoncomputable def %s_rR : List Nat := %s\nnoncomputable def %s_rI : List Nat := %s\n' % (n, ll(c['pc']), n, ll(c['h']), n, ll(c['rad'][:11]), n, ll(c['rad'][11:]))
            + 'noncomputable def %s_Xn : List (Nat × Nat) := [%s]\n' % (n, ',\n '.join('(%d, %d)' % (packN(cd, x[0], bx), packN(cd, x[1], bx)) for x in c['X']))
            + 'noncomputable def %s_X : List MixTM5.CT := %s_Xn.map (ctN (pos %d %d %d %d) %d %d)\n' % (n, n, c['W'], cd, *W3[cd], bx, c['SX'])
            + 'noncomputable def %s_cp : List CP := %s\nnoncomputable def %s_tr : KT := %s\n' % (n, cps(p.strip()), n, t.strip())
            + 'theorem k%d : killF %d %s %s K%d K%d K%d %s_pc %s_h %s_rR %s_rI %s_X %s_cp %s_tr = true := by decide +kernel\n\n' % (i, dg, 'true' if fo in ('HZ', 'NZ1', 'NZ2') else 'false', 'true' if fo in ('MZ1S', 'MZ2S') else 'false', gR, gM, cd, *([n] * 7)))
    return ('import GKF.D2\nimport FLW494.EncV2\nimport MixTMKitLok160V1\n\nset_option autoImplicit false\nset_option linter.all false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
        + '/-! %s (ssgc2esc1b, grp/py/gen_k_v%d.py, 2026-12-24; input 3, hD): KILL CHECKS (GKF.killF) of %d pair certificates of the group %s (data as in GP3F.KG3 / KG4). -/\n\nnamespace %s\n\nopen HDP1.KL2 GKF MixTM5 MixTMKits5 FLW494\n\n' % (m, 1 if FIRST.fullmatch(g) else 2, len(C), g, m)
        + ''.join(s) + 'end %s\n\n' % m + ''.join('#print axioms %s.k%d\n' % (m, i) for i, _ in F))
if __name__ == '__main__':
    m, a, b, c, o = sys.argv[1:6]; C = [json.loads(l) for l in open(a)]; F = [(int(l.split('\t')[0]), l.split('\t')[1].strip()) for l in open(b)]; T = open(c).readlines()
    if not (len(C) == len(F) == len(T)): raise SystemExit('%s: %d certificates, %d forms, %d trees' % (m, len(C), len(F), len(T)))
    open(o, 'w').write(text(m, C, F, T))
