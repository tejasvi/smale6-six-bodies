#!/usr/bin/env python3
"""light_inplace_v3.py SRCDIR OUTDIR FILE.lean .. : writes the same file with the same names and statements; only the proof of check_row_rin changes to the fast check PKL.Fast.rowRinF on the same data (then PKL.Fast.rowRinL_of_F and PKL.rowRinL_eq), and the side conditions hpcs and progOK_of_b come from PKLK.SideV1."""
import os, re, sys
sys.set_int_max_str_digits(0)
S, O = sys.argv[1:3]; F = []
for a in sys.argv[3:]: F += open(a[1:]).read().split() if a[0] == '@' else [a]
PAT = re.compile(r'(theorem check_row_rin : rowRinTestG \(imix (K\d+) \w+\)\.S (\w+)\s*\(ANg \(imix K\d+ \w+\) (\d+) \w+ YR.*?\(BNg \(imix (K\d+) \w+\) (\d+) \w+ YM.*?radN rinN = true) := by\s+decide \+kernel\n', re.S)
hexl = lambda t: re.sub(r'(?<![\w.])\d{19,}', lambda m: 'nat_lit 0x%x' % int(m.group(0)), t)
D = 'ts6 tsY pcs parSt lamSt cenSt ySt radN rinN'
KF = {'K5': 'PKL.Fast.kitF_K5', 'K6': 'PKL.Fast.kitF_K6', 'K8': 'PKL.Fast.kitF_K8', 'K10': 'PKL.Fast.kitF_K10', 'K12': 'PKLK.kitF_K12'}
n = 0
for f in F:
    t = open('%s/%s' % (S, f)).read(); q = '%s/%s' % (O, f); imp = set(); pos = 0; out = []
    for m in PAT.finditer(t):
        KR, N, DR, KM, DM = m.group(2), m.group(3), m.group(4), m.group(5), m.group(6); CH = re.findall(r'^open PK2\.(\w+)\s*$', t[:m.start()], re.M)[-1]
        assert KR in KF and KM in KF, ('kit without the fast form', KR, KM); imp |= {'PKL.Bridge2', 'PKLF.KitsV1', 'PKC.Ch' + CH, 'PKC.Cse%s_ok' % CH} | ({'PKLK.K12F'} if 'K12' in (KR, KM) else set())
        out += [t[pos:m.start()], '/-- the fast check on the same data -/\ntheorem light_ok : PKL.Fast.rowRinF %s %s %s %s 96 %s %s PKC.Cse%s.prog2 PKC.Cse%s.out2 = true := by decide +kernel\n\n' % (KR, KM, DR, DM, D, N, CH, CH), m.group(1),
                ' :=\n  (PKL.rowRinL_eq %s %s %s_lok %s_lok %s %s 96 %s %s PKC.Ch%s.body PKC.Ch%s.outB).symm.trans\n    (PKL.Fast.rowRinL_of_F %s %s 96 %s %s %s %s PKC.Cse%s.cse light_ok)\n' % (KR, KM, KR, KM, DR, DM, D, N, CH, CH, DR, DM, D, N, KF[KR], KF[KM], CH)]; pos = m.end()
    t3 = ''.join(out) + t[pos:]
    if True:
        t3, n1 = re.subn(r'(theorem hpcs : [^\n]*?inMF (K\d+) \(pcs\.getD i \[\]\) = true :=) by decide \+kernel', r'\1 PKLK.hpcs_of \2 pcs (by decide +kernel)', t3)
        t3, n2 = re.subn(r'(theorem progOK_of_b \(p : List Ins\) \(h : p\.all insOKb = true\) : ProgOK p :=) by\n(?:  [^\n]*\n)+', r'\1 PKLK.progOK_of_b p h\n', t3)
        if n1 or n2: imp.add('PKLK.SideV1')
    assert t.count('theorem check_row_rin') == (len(out) // 4), (f, 'a check_row_rin was not recognised'); t2 = hexl(t3)
    if imp: assert 'def wd : ℕ := 96' in t2 or not re.search(r'def wd', t2); k = t2.index('import '); t2 = t2[:k] + ''.join('import %s\n' % i for i in sorted(imp)) + t2[k:]
    os.makedirs(os.path.dirname(q), exist_ok=True); open(q + '.part', 'w').write(t2); os.replace(q + '.part', q); n += 1
print('files', n)
