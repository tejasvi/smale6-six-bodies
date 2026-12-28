import os, re, sys
sys.set_int_max_str_digits(0)
SRC, O, CH = sys.argv[1:4]
mod = os.path.basename(SRC)[:-5]; q = re.fullmatch(r'([A-Z][A-Z0-9]*?)B(\d{4})', mod); assert q, mod
TAG, NO = q.groups(); LM, HM = 'Gam2Sq1.SVL.%sL%s' % (TAG, NO), 'Gam2Sq1.SVC.%s' % mod
pl, ph = '%s/%s.lean' % (O, LM.replace('.', '/')), '%s/%s.lean' % (O, HM.replace('.', '/'))
if os.path.exists(ph): sys.exit(0)
t = open(SRC).read()
parts = re.split(r'^-- ==== (\S+) ====\n', t, flags=re.M); head, secs = parts[0], list(zip(parts[1::2], parts[2::2]))
assert len(secs) % 4 == 0 and secs, (mod, len(secs))
BIG = ('ts6', 'tsY', 'radN', 'rinN', 'pcs', 'parSt', 'lamSt', 'cenSt', 'ySt')
hexl = lambda s: re.sub(r'\d{19,}', lambda m: 'nat_lit 0x%x' % int(m.group(0)), s)
core = lambda s: s.replace('ℕ', 'Nat').replace('ℤ', 'Int')
lt, hv, cells = [], [], []
for i in range(0, len(secs), 4):
    c = secs[i][0]; assert [s[0] for s in secs[i:i + 4]] == [c, c + 'K', c + 'R', c + 'T'], (mod, [s[0] for s in secs[i:i + 4]])
    d, k, r, h = (s[1] for s in secs[i:i + 4]); cells.append(c); L = 'Gam2Sq1.SVL.%s' % c
    assert 'namespace PK2.%s\n' % c in d and 'def wd : ℕ := 96\n' in d, (mod, c)
    lt.append('namespace %s\n' % L)
    for n in BIG:
        ms = list(re.finditer(r'^noncomputable def %s : (.*?) := (.*?)(?=\n\n)' % n, d, re.S | re.M)); assert len(ms) == 1, (mod, c, n, len(ms)); m = ms[0]
        v = m.group(2) if n == 'pcs' else hexl(m.group(2)); lt.append('noncomputable def %s : %s := %s\n' % (n, core(m.group(1)), core(v)))
        d = d[:m.start()] + 'noncomputable def %s : %s := %s.%s' % (n, m.group(1), L, n) + d[m.end():]
    g = re.findall(r'theorem check_row_rin : rowRinTestG \(imix (K\d+) (K\d+)_lok\)\.S (\d+)\n    \(ANg \(imix (K\d+) \w+\) (\d+) (\d+) YR .*?\n    \(BNg \(imix (K\d+) (K\d+)_lok\) (\d+) (\d+) YM ', r, re.S)
    assert len(g) == 1, (mod, c, 'R form'); KR, KR2, N, KR3, DR, N2, KM, KM2, DM, N3 = g[0]; assert KR == KR2 == KR3 and KM == KM2 and N == N2 == N3, (mod, c, g[0])
    assert KR in ('K5', 'K6', 'K8', 'K10') and KM in ('K5', 'K6', 'K8', 'K10'), (mod, c, KR, KM)
    lt.append('theorem ok : rowRinF %s %s %s %s 96 ts6 tsY pcs parSt lamSt cenSt ySt radN rinN %s Gam2Sq1.SVL.Cse%s.prog2 Gam2Sq1.SVL.Cse%s.out2 = true := by decide +kernel\nend %s\n' % (KR, KM, DR, DM, N, CH, CH, L))
    assert r.count(' = true := by\n  decide +kernel\n') == 1, (mod, c, 'R proof')
    a9 = ' '.join('%s.%s' % (L, n) for n in ('ts6', 'tsY', 'pcs', 'parSt', 'lamSt', 'cenSt', 'ySt', 'radN', 'rinN'))
    r = r.replace(' = true := by\n  decide +kernel\n', ''' = true :=
  (PKL.rowRinL_eq %s %s %s_lok %s_lok %s %s 96 %s %s Gam2Sq1.SVL.Ch%s.body Gam2Sq1.SVL.Ch%s.outB).symm.trans
    (PKL.Fast.rowRinL_of_F %s %s 96 %s %s PKL.Fast.kitF_%s PKL.Fast.kitF_%s Gam2Sq1.SVL.Cse%s.cse %s.ok)
''' % (KR, KM, KR, KM, DR, DM, a9, N, CH, CH, DR, DM, a9, N, KR, KM, CH, L))
    hv += ['-- ==== %s ====\n' % c + d, '-- ==== %sK ====\n' % c + k, '-- ==== %sR ====\n' % c + r, '-- ==== %sT ====\n' % c + h]
imps = re.findall(r'^import \S+\n', head, re.M); rest = re.sub(r'^import \S+\n', '', head, flags=re.M)
assert ''.join(imps) == head[:len(''.join(imps))], (mod, 'imports first')
new = ['import PKL.Bridge2\n', 'import PKLF.KitsV1\n', 'import Gam2Sq1.SVL.Ch%s\n' % CH, 'import Gam2Sq1.SVL.Cse%s_ok\n' % CH, 'import %s\n' % LM]
def w(p, s):
    os.makedirs(os.path.dirname(p), exist_ok=True); open(p + '.part', 'w').write(s); os.replace(p + '.part', p)
w(pl, 'import PKLF.FastV3\nimport Gam2Sq1.SVL.Cse%s\n\nset_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n/-! # %s: light certificates (PKL.Fast.rowRinF) of the row P cells %s .. %s of %s (light_rowp_v1.py) -/\n\nopen MixTM5 MixTMKitsW192 PKL PKL.Fast\n\n' % (CH, LM, cells[0], cells[-1], HM) + '\n'.join(lt))
w(ph, ''.join(imps + new) + rest.replace('(bandA2pk1, py/emit_rowp_v', '(bandA2pk1, light form by py/light_rowp_v1.py of py/emit_rowp_v', 1) + ''.join(hv))
print(LM, HM, len(cells))
