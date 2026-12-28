"""light_form.py SRC.lean OUTROOT CHART: one finished text with ten cells (sections data, K, R, T and held) in two files.  The light file imports no Mathlib: the large numbers of every cell and the theorem ok : rowRinF .. = true (decide +kernel).
The heavy file keeps the module name and all declarations; the large numbers are names of the light file and check_row_rin comes from ok through PKL.rowRinL_eq and PKL.Fast.rowRinL_of_F.  env PKGC, PKGL: first part of the names of the heavy and of the light file."""
import os, re, sys
sys.set_int_max_str_digits(0)
SRC, O, CH = sys.argv[1:4]; PCH = os.environ.get('WCHART', 'BA2RL') if CH == 'E3W' else 'BA2RL'
mod = os.path.basename(SRC)[:-5]; q = re.fullmatch(r'([A-Z][A-Z0-9]*?)B(\d{4})', mod); assert q, mod
PKGC = os.environ.get('PKGC', 'WHSC'); TAG, NO = q.groups(); PKGL = os.environ.get('PKGL', 'WHSL'); LM, HM = '%s.%sL%s' % (PKGL, TAG, NO), '%s.%s' % (PKGC, mod); KF = lambda K: ('WHPL.KitF%sV1.kitF_%s' % (K[1:], K)) if K in ('K3', 'K4') else 'PKL.Fast.kitF_%s' % K; USEK = set()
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
    d, k, r, h = (s[1] for s in secs[i:i + 4]); cells.append(c); L = '%s.%s' % (PKGL, c)
    wq = re.search(r'def wd : ℕ := (96|128)\n', d); assert 'namespace PK2.%s\n' % c in d and wq, (mod, c); WQ = wq.group(1)
    lt.append('namespace %s\n' % L)
    for n in BIG:
        ms = list(re.finditer(r'^noncomputable def %s : (.*?) := (.*?)(?=\n\n)' % n, d, re.S | re.M)); assert len(ms) == 1, (mod, c, n, len(ms)); m = ms[0]
        v = m.group(2) if n == 'pcs' else hexl(m.group(2)); lt.append('noncomputable def %s : %s := %s\n' % (n, core(m.group(1)), core(v)))
        d = d[:m.start()] + 'noncomputable def %s : %s := %s.%s' % (n, m.group(1), L, n) + d[m.end():]
    g = re.findall(r'theorem check_row_rin : rowRinTestG \(imix (K\d+) (K\d+)_lok\)\.S (\d+)\n    \(ANg \(imix (K\d+) \w+\) (\d+) (\d+) YR .*?\n    \(BNg \(imix (K\d+) (K\d+)_lok\) (\d+) (\d+) YM ', r, re.S)
    assert len(g) == 1, (mod, c, 'R form'); KR, KR2, N, KR3, DR, N2, KM, KM2, DM, N3 = g[0]; assert KR == KR2 == KR3 and KM == KM2 and N == N2 == N3, (mod, c, g[0])
    assert KR in ('K3', 'K4', 'K5', 'K6', 'K8', 'K10') and KM in ('K3', 'K4', 'K5', 'K6', 'K8', 'K10'), (mod, c, KR, KM)
    USEK.update(K for K in (KR, KM) if K in ('K3', 'K4'))
    lt.append('theorem ok : rowRinF %s %s %s %s %s ts6 tsY pcs parSt lamSt cenSt ySt radN rinN %s %s.Cse%s.prog2 %s.Cse%s.out2 = true := by decide +kernel\nend %s\n' % (KR, KM, DR, DM, WQ, N, PCH, CH, PCH, CH, L))
    assert r.count(' = true := by\n  decide +kernel\n') == 1, (mod, c, 'R proof')
    a9 = ' '.join('%s.%s' % (L, n) for n in ('ts6', 'tsY', 'pcs', 'parSt', 'lamSt', 'cenSt', 'ySt', 'radN', 'rinN'))
    r = r.replace(' = true := by\n  decide +kernel\n', (''' = true :=
  (PKL.rowRinL_eq %s %s %s_lok %s_lok %s %s ''' + WQ + ''' %s %s %s.Ch%s.body %s.Ch%s.outB).symm.trans
    (PKL.Fast.rowRinL_of_F %s %s ''' + WQ + ''' %s %s %s %s %s.Cse%s.cse %s.ok)
''' ) % (KR, KM, KR, KM, DR, DM, a9, N, PCH, CH, PCH, CH, DR, DM, a9, N, KF(KR), KF(KM), PCH, CH, L))      # rowRinL_of_F: K, KM implicit (PKLF.MainV1 variable {K KM : PK})
    hv += ['-- ==== %s ====\n' % c + d, '-- ==== %sK ====\n' % c + k, '-- ==== %sR ====\n' % c + r, '-- ==== %sT ====\n' % c + h]
imps = re.findall(r'^import \S+\n', head, re.M); rest = re.sub(r'^import \S+\n', '', head, flags=re.M)
assert ''.join(imps) == head[:len(''.join(imps))], (mod, 'imports first')
new = ['import PKL.Bridge2\n', 'import PKLF.KitsV1\n'] + ['import WHPL.KitF%sV1\n' % K[1:] for K in sorted(USEK)] + ['import %s.Ch%s\n' % (PCH, CH), 'import %s.Cse%s_ok\n' % (PCH, CH), 'import %s\n' % LM]
def w(p, s):
    os.makedirs(os.path.dirname(p), exist_ok=True); open(p + '.part', 'w').write(s); os.replace(p + '.part', p)
w(pl, 'import PKLF.FastV3\nimport ' + PCH + '.Cse%s\n\nset_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n/-! # %s: light certificates (PKL.Fast.rowRinF) of the row P cells %s .. %s of %s (light_rowp_v1.py) -/\n\nopen MixTM5 MixTMKitsW192 PKL PKL.Fast\n\n' % (CH, LM, cells[0], cells[-1], HM) + '\n'.join(lt))
w(ph, ''.join(imps + new) + rest.replace('(generated from the list of cells', '(light form, generated from the list of cells', 1) + ''.join(hv))
print(LM, HM, len(cells))
