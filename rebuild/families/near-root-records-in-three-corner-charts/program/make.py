"""make.py MODULE OUT: writes the Lean text of one module CornerLean1H1.LZ<chart>_<box>_R<root><part> to OUT/CornerLean1H1/..lean
make.py --many NAMES OUT: the same for every name of a file

A leaf is a box in one of three charts of the corner (T, Vpp, Vpm; six fractions in the name, m = minus, o = over) and one of the two outer solutions
(R1, R2). Its texts: RecV1 with the numbers (104 records), Ch0V1 .. Ch12V1 and Sep0V1 .. Sep8V1 with the tests, V1 with what follows from them, and ZV1
where two classes of the corner have certificates of their own. Only RecV1 holds digits; they are searched anew out of the box:
follow.py leads the solutions from one reference point to the centre of the box, start_list.py sorts them by their charts, leaf_record.py makes the records
and tests them exactly in whole numbers."""
import hashlib, json, os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Fr

sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), 'data')
SETTING = {  # the matrix library and numpy choose their kernels by the processor; these lines choose them in its place
    'A': dict(OPENBLAS_CORETYPE='SkylakeX'),
    'B': dict(OPENBLAS_CORETYPE='Haswell', OPENBLAS_L2_SIZE='512', NPY_DISABLE_CPU_FEATURES='X86_V4 AVX512_ICL AVX512_SPR'),
    'C': dict(OPENBLAS_CORETYPE='SkylakeX', OPENBLAS_L2_SIZE='2048'),
    'D': dict(OPENBLAS_CORETYPE='Haswell', OPENBLAS_L2_SIZE='512')}
PFX, LAY, CH, SEPP = 'CornerLean1H1', 'LAY_n3d8s184', 8, 600
CHARTS = {'T': ('CornerLean1H1.Tab.tabsuT_n3d8', 'CornerLean1H1.TabCornerV1', 'CornerLean1H1.Tab.KTT', 'fun P => 0 < P 2'),
          'Vpp': ('CornerLean1H1.TabVp.tabsuVpp_n3d8', 'CornerLean1H1.TabCornerVpV1', 'CornerLean1H1.TabVp.KTVpp', 'fun P => P 1 ≠ 0'),
          'Vpm': ('CornerLean1H1.TabVp.tabsuVpm_n3d8', 'CornerLean1H1.TabCornerVpV1', 'CornerLean1H1.TabVp.KTVpm', 'fun P => P 1 ≠ 0')}
MENU = {'T2': 'CornerLean1.VZero.eT2', 'T3re': 'CornerLean1.VZero.eT3'}
HEAD = 'set_option autoImplicit false\nset_option maxRecDepth 100000\n'
HEAD0 = HEAD + 'set_option maxHeartbeats 0\n'


class Leaf:
    def __init__(self, row):
        self.name, self.writer, self.setting, self.digits, self.u, corner = row
        self.chart, box, self.root = re.fullmatch(r'LZ(T|Vpp|Vpm)_(.*)_R([12])', self.name).groups()
        self.box = box
        self.q = [Fr(x.replace('m', '-').replace('o', '/')) for x in box.split('_')]
        self.rec = 'rec_%s_%s.json' % (self.chart, box)
        self.corner = [x.split(':') for x in corner.split(';')] if corner != '-' else []        # class : test : seven radii
        self.K, self.K0 = 104, 104 - len(self.corner)
        self.ns = '%s.D3PTMZ.%s' % (PFX, self.name)


TABLE = {}


def find(name):
    if not TABLE:
        with open(os.path.join(DATA, 'leaves.tsv')) as f:
            TABLE.update({line.split('\t', 1)[0]: line.rstrip('\n').split('\t') for line in f})      # whole at once: several threads read it
    if name not in TABLE:
        sys.exit('no such leaf in the table of this folder: ' + name)
    return Leaf(TABLE[name])


# ---- the numbers -------------------------------------------------------------------------------------------------------------------------------------
def centre(L):
    """centre and half widths in the chart, and the same centre in the parameters tau, m2, t"""
    c = [(L.q[2 * i] + L.q[2 * i + 1]) / 2 for i in range(3)]
    h = [(L.q[2 * i + 1] - L.q[2 * i]) / 2 for i in range(3)]
    half = (1 - c[0] ** 3) / 2
    if L.chart == 'T':
        return c, h, (c[0], half + c[2] ** 3 * c[1], c[2])
    return c, h, (c[0], half + (1 if L.chart == 'Vpp' else -1) * c[1] ** 6, c[1] ** 2 * c[2] ** 2)


def numbers(L, setting, work):
    env = dict(PATH=os.environ.get('PATH', ''), LANG='C.UTF-8', OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1', D2='1', D3='-1',
               KILLMENU='T3re,T2,S,T3ab,KillK,KillK2,T3ab2', VCROSS='off', SEEDROOTS=L.root, SEEDRES='1e-7', E2MODE='skip', **SETTING[setting])
    if 'LD_PRELOAD' in os.environ:
        env['LD_PRELOAD'] = os.environ['LD_PRELOAD']
    at = lambda n: os.path.join(work, setting + n)

    def run(program, *args, allow=(0,)):
        r = subprocess.run([sys.executable, '-I', '-B', os.path.join(HERE, program)] + [str(a) for a in args], env=env, capture_output=True, text=True)
        if r.returncode not in allow:
            raise RuntimeError('%s: %s' % (program, (r.stderr or r.stdout)[-600:]))
    c, h, P = centre(L)
    run('follow.py', 'track', os.path.join(DATA, 'reference_PM.json'), *P, at('a.json'), 0, allow=(0, 4))   # 4: some classes were lost; start_list.py says which may
    run('start_list.py', at('a.json'), at('b.json'), L.root)
    run('leaf_record.py', L.chart, DATA, at('b.json'), at('c.json'), json.dumps(dict(u=L.u, corner={x[0]: x[2].split(',') for x in L.corner})), 8,
        os.environ.get('PROCESSES') or 1, *c, *h)
    with open(at('c.json')) as f:
        return json.load(f)


def out(e):
    return '(.out %d)' % e[1] if e[0] == 'out' else '(.conj %s)' % out(e[1]) if e[0] == 'conj' else '(.mul %s %s)' % (out(e[1]), out(e[2]))


def atom(a):
    return '.%s %s' % (a[0], ' '.join([out(x) for x in a[1:] if isinstance(x, list)] + [str(int(x)) for x in a[1:] if not isinstance(x, list)]))


def tube(r):
    li = lambda x: '[' + ', '.join(x) + ']'
    hx = lambda v: '(nathex%% "%s")' % v
    pair = lambda p: '(%s, %s)' % (hx(p[0]), hx(p[1]))
    return '⟨%d, %s, %s, %s, [], %s, %s⟩' % (r['kind'], li(map(pair, r['cen'])), li(r['rad']), li(li(map(pair, row)) for row in r['Y']),
                                            li(map(atom, r['atoms'])), li('(%s, %s, (nat_lit %s), (nat_lit %s))' % (hx(k[0]), hx(k[1]), k[2], k[3]) for k in r['keys']))


def classes(L):
    return ', '.join('c%s %s' % (x[0], x[1]) for x in L.corner) or 'none'


def rec_text(L, d):
    K = L.K
    key, sign, plus = ([[z] * K for _ in range(K)] for z in ('0', '0', 'false'))
    for i, j, k, n in d['pairs']:
        key[i][j] = str(k)
        if n is not None:
            sign[i][j], plus[i][j] = str(n), 'true'
    mat = lambda M: '[' + ',\n  '.join('[' + ', '.join(row) + ']' for row in M) + ']'
    whole = lambda c: '(Int.ofNat (nat_lit %d))' % c if c >= 0 else '(Int.negSucc (nat_lit %d))' % (-c - 1)
    s = 'import PTMCore1.RBCoreV2\nimport PTMCore1.LayV1\n\n%s\n' % HEAD
    s += ('/-! # %s.%sRecV1 (cornerLean1h1 py/emit_leafz_v%s.py): far root %s of %s (chart %s)\n%d class records (kinds 0 / 1 / 2) + %d corner plain tubes (killfail, '
          'classes %s) at the end, 1 u-tube record. -/\n\n') % (PFX, L.name, L.writer, L.root, L.rec, L.chart, L.K0, len(L.corner), classes(L))
    s += 'namespace %s\n\nopen PTM PTMCore1\n\n' % L.ns
    s += 'def CS : List Int := [%s]\ndef HS : List Nat := [%s]\n\n' % (', '.join(map(whole, d['cs'])), ', '.join('(nat_lit %d)' % x for x in d['hs']))
    s += 'theorem box_ok : boxB %s CS HS = true := by decide +kernel\n\nnoncomputable def RU : TubeC := %s\n\n' % (LAY, tube(d['u']))
    s += ''.join('noncomputable def RC%d : TubeC := %s\n\n' % (i, tube(r)) for i, r in enumerate(d['tubes']))
    s += 'noncomputable def R : List TubeC := [%s]\n\n' % ', '.join('RC%d' % i for i in range(K))
    s += '/-- the number of record tubes; the corner plain tubes are `R[K0]`, `R[K0 + 1]`, .. -/\ndef K0 : Nat := %d\n\n' % L.K0
    s += 'def KSM : List (List Nat) := %s\n\ndef KNM : List (List Nat) := %s\n\ndef SGM : List (List Bool) := %s\n\nend %s\n' % (mat(key), mat(sign), mat(plus), L.ns)
    return s


# ---- the tests ---------------------------------------------------------------------------------------------------------------------------------------
def groups(K):
    """rows of the table of pairs, cut into parts of at least SEPP pairs"""
    G, cur, n = [], [], 0
    for i in range(K):
        cur.append(i)
        n += K - 1 - i
        if n >= SEPP:
            G.append(cur)
            cur, n = [], 0
    return G + [cur] if cur else G


def ch_text(L, c):
    _, mod, KT, _ = CHARTS[L.chart]
    rows = range(c * CH, min(L.K, (c + 1) * CH))
    if not rows:
        sys.exit('no such part')
    return ('import %s.%sRecV1\nimport %s\n\n%s\nnamespace %s\n\nopen PTM PTMCore1\n\n' % (PFX, L.name, mod, HEAD0, L.ns)
            + ''.join('theorem t%d : chunkBC %s %s (pins %s CS HS) R %d 1 = true := by decide +kernel\n\n' % (i, LAY, KT, LAY, i) for i in rows)
            + 'end %s\n\n' % L.ns + ''.join('#print axioms %s.t%d\n' % (L.ns, i) for i in rows))


def sep_text(L, g):
    G = groups(L.K)
    if g >= len(G):
        sys.exit('no such part')
    return ('import %s.%sRecV1\nimport PTMCore1.LeafCoreV2\nimport SPSP1.D3PTMSepRowsV1\n\n%s\nnamespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM\n\n' % (PFX, L.name, HEAD0, L.ns)
            + ''.join('theorem s%d : sepRB %s (keysOfC %s R) %d KSM %d 1 = true := by decide +kernel\n\n' % (i, LAY, LAY, L.K, i) for i in G[g])
            + 'end %s\n\n' % L.ns + ''.join('#print axioms %s.s%d\n' % (L.ns, i) for i in G[g]))


def base_text(L):
    TAB, _, KT, QZ = CHARTS[L.chart]
    K, ns, PS, KEYS, plain = L.K, L.ns, '(pins %s CS HS)' % LAY, '(keysOfC %s R)' % LAY, not L.corner
    s = ''.join('import %s.%sCh%dV1\n' % (PFX, L.name, c) for c in range((K + CH - 1) // CH)) + ''.join('import %s.%sSep%dV1\n' % (PFX, L.name, g) for g in range(len(groups(K))))
    s += 'import SPSP1.D3PTMLeafNBGV2\nimport CornerLean1.LeafZEncV1\nimport CornerLean1.VZeroLEKV1\nimport CornerLean1H1.LeafZHelpV1\n\n%s\n' % HEAD0
    s += ('/-! # %s.%sV1 (cornerLean1h1 py/emit_leafz_v%s.py): LeafZ base leaf of far root %s of %s (chart %s)\n\n'
          '`R` = %d record tubes (kinds 0 / 1 / 2) ++ %d corner plain tubes; family atoms `ATZ` (record atoms; corner menu atoms `CA`).\n'
          'Exports for cornerLean1 `LeafZTab.regOfTabZ` / mmNear1 `joinPieceChartWsuQ`: `TABZ`, `CS`, `HS`, `R`, `RU`, `KSM`, `KNM`, `SGM`, `QZ`,\n'
          '`ATZ`, `hk`, `box_ok`, `hlen`, `side_ok`, `chunk_all`, `tubeU_ok`, `sep_ok`, `sepS_ok`, `hks_ok`, `lay_ok`, `hkOKZ`, `hTF`%s. -/\n\n') % (
        PFX, L.name, L.writer, L.root, L.rec, L.chart, L.K0, len(L.corner),
        ', `hZ`, `F1` (no corner tubes: `hkZcor` vacuous)' if plain else '; `hkZcor` / `hZ` / `F1` in the Z module (cornerLean1 corner certificates)')
    s += 'namespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM CornerLean1H1.LeafZHelp\n\ntheorem c1 : chunkBC %s %s %s R 0 1 = true := t0\n\n' % (ns, LAY, KT, PS)
    s += ''.join('theorem c%d : chunkBC %s %s %s R 0 %d = true := @chunkBC_cat %s %s %s R %d 0 1 c%d t%d\n\n' % (i + 1, LAY, KT, PS, i + 1, LAY, KT, PS, i, i, i) for i in range(1, K))
    s += 'theorem hlen : R.length = %d := by decide +kernel\n\n' % K
    s += 'theorem chunk_all : chunkBC %s %s %s R 0 R.length = true := by\n  rw [hlen]\n  exact c%d\n\n' % (LAY, KT, PS, K)
    s += 'theorem tubeU_ok : tubeBC %s %s (pins %s CS HS) RU = true := by decide +kernel\n\n' % (LAY, KT, LAY)
    s += 'theorem side_ok : sideB %s.nK (fun _ => []) R RU = true := by decide +kernel\n\n' % TAB
    s += 'theorem r0 : sepRB %s %s %d KSM 0 1 = true := s0\n\n' % (LAY, KEYS, K)
    s += ''.join('theorem r%d : sepRB %s %s %d KSM 0 %d = true := @sepRB_cat %s %s %d KSM %d 0 1 r%d s%d\n\n' % (i, LAY, KEYS, K, i + 1, LAY, KEYS, K, i, i - 1, i) for i in range(1, K))
    s += 'theorem sep_ok : sepB %s %s (pairsOf R.length KSM) = true := by\n  rw [hlen]\n  exact sepB_pairsOf_of_rows r%d\n\n' % (LAY, KEYS, K - 1)
    s += 'theorem sepS_ok : sepSB %s (keysOfC %s R) (quadsOf R.length KNM SGM) = true := by decide +kernel\n\n' % (LAY, LAY)
    s += 'theorem hks_ok : hksBNX R KSM KNM SGM %s.xdT = true := by decide +kernel\n\ntheorem lay_ok : LayOK %s := ⟨%s_ok, by decide, by decide⟩\n\n' % (TAB, LAY, LAY)
    s += '/-- the leaf table (base system) -/\nnoncomputable abbrev TABZ := (%s).toLeafTabNBG\n\n' % TAB
    s += '/-- the chart side condition of the family (`Q`) -/\ndef QZ : (ℕ → ℝ) → Prop := %s\n\n' % QZ
    s += '/-- the corner menu atoms of the corner plain tubes, in record order (%s) -/\nnoncomputable def CA : List (List KA) := [%s]\n\n' % (
        classes(L), ', '.join('[.imNe %s]' % MENU[x[1]] for x in L.corner))
    s += '/-- the family atoms -/\nnoncomputable def ATZ : Fin R.length → List KA := atomsZOf R K0 CA\n\n'
    s += 'theorem hk : ∀ i : Fin R.length, (R.getD i default).kind < TABZ.nK := fun i => (side_of_B side_ok i.2).1\n\n'
    s += 'theorem menuZ_ok : menuZB TABZ.specM R K0 CA = true := by decide +kernel\n\n'
    s += 'theorem hkOKZ : ∀ i : Fin R.length, (TABZ.pk (kixOf R hk i)).killOK (ATZ i) := hkOKZ_of_menuZB TABZ hk K0 CA menuZ_ok\n\n'
    s += ("theorem hTF : ∀ i : Fin R.length, TubeFactsC %s CS HS (TABZ.pk (kixOf R hk i)).PK (decTube %s (R.getD i default)) :=\n"
          "  CornerLean1.LeafZEnc.tabTF' TABZ lay_ok box_ok chunk_all hk\n\n") % (LAY, LAY)
    if plain:
        s += ('/-- the box facts (no corner tube) -/\ntheorem hZ : CornerLean1.GlueZQ.BoxTubesOKNBGZ QZ CS HS (CornerLean1.LeafZTab.boxOfTabZ TABZ R RU hk ATZ KSM KNM SGM) :=\n'
              '  CornerLean1.LeafZTab.boxOKOfTabZ TABZ lay_ok rfl box_ok rfl R RU side_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok sepS_ok hks_ok QZ ATZ hkOKZ\n'
              '    (fun i hne => absurd (atomsZOf_rec %s i (by have h1 := i.2; have h2 := hlen; unfold K0; omega)) hne)\n\n'
              '/-- **the base family** (no corner tube; = regOfTabZ ..) -/\nnoncomputable def F1 := CornerLean1.GlueZQ.regZ _ hZ\n\n') % LAY
    s += 'end %s\n\n' % ns
    names = ['chunk_all', 'tubeU_ok', 'side_ok', 'sep_ok', 'sepS_ok', 'hks_ok', 'menuZ_ok', 'hkOKZ', 'hTF'] + (['hZ', 'F1'] if plain else [])
    return s + ''.join('#print axioms %s.%s\n' % (ns, n) for n in names)


def z_text(L):
    if not L.corner:
        sys.exit('this leaf has no module ZV1')
    cert = ['CornerLean1.CornerT.c%s_%s' % (x[0], L.box) if L.chart == 'T' else 'CornerLean1.CornerVp.c%s_%s_%s' % (x[0], L.chart, L.box) for x in L.corner]
    kind = 'CornerLean1.PkgCorner.KT_LEKSQ' if L.chart == 'T' else 'CornerLean1.PkgCornerVp.K%s_LEKSQ' % L.chart
    s = 'import %s.%sV1\nimport %s.LeafZCorV1\n' % (PFX, L.name, PFX) + ''.join('import %s.ZV1\n' % c for c in cert) + '\n%s\n' % HEAD0
    s += ("/-! # %s.%sZV1 (cornerLean1h1 py/emit_leafz_z_v1.py): the base family of far root %s of %s (chart %s)\n\n"
          "Corner plain tubes R[%d..%d] (%s) killed at zeros by cornerLean1's certificates; `hZ` = `boxOKOfTabZ ..`, `F1` = `regZ _ hZ`\n"
          "(= `CornerLean1.LeafZTab.regOfTabZ ..`). -/\n\n") % (PFX, L.name, L.root, L.rec, L.chart, L.K0, L.K - 1, classes(L))
    s += 'namespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM CornerLean1H1.LeafZHelp\n\n' % L.ns
    s += "/-- **the box facts**, corner kills from cornerLean1's certificates -/\n"
    s += 'theorem hZ : CornerLean1.GlueZQ.BoxTubesOKNBGZ QZ CS HS (CornerLean1.LeafZTab.boxOfTabZ TABZ R RU hk ATZ KSM KNM SGM) :=\n'
    s += '  CornerLean1.LeafZTab.boxOKOfTabZ TABZ lay_ok rfl box_ok rfl R RU side_ok chunk_all tubeU_ok rfl KSM KNM SGM sep_ok\n    sepS_ok hks_ok QZ ATZ hkOKZ\n'
    s += '    (hkZcor_of (cs := CS) (hs := HS) TABZ hk K0 CA QZ (fun i hi => by\n      obtain ⟨iv, hiv⟩ := i\n'
    s += "      have hl : iv < %d := by have h := hiv; rw [hlen] at h; exact h\n      have hi' : %d ≤ iv := hi\n" % (L.K, L.K0)
    s += '      have hc : %s := by omega\n' % ' ∨ '.join('iv = %d' % (L.K0 + j) for j in range(len(cert)))
    s += '      rcases hc with %s\n' % ' | '.join('rfl' for _ in cert)
    s += '\n'.join('      · exact hkZcor_at TABZ hk K0 CA QZ ⟨%d, hiv⟩ hi %s.recPl rfl %s rfl\n          [PTMCore1.KA.imNe %s] rfl %s.hkZ' % (
        L.K0 + j, c, kind, MENU[L.corner[j][1]], c) for j, c in enumerate(cert)) + '))\n\n'
    s += '/-- **the base family of the box** (`= CornerLean1.LeafZTab.regOfTabZ ..`) -/\nnoncomputable def F1 := CornerLean1.GlueZQ.regZ _ hZ\n\n'
    return s + 'end %s\n\n#print axioms %s.hZ\n#print axioms %s.F1\n' % (L.ns, L.ns, L.ns)


def write(module, home):
    m = re.fullmatch(r'CornerLean1H1\.(LZ(?:T|Vpp|Vpm)_[0-9om_]+_R[12])(RecV1|Ch(\d+)V1|Sep(\d+)V1|V1|ZV1)', module)
    if not m:
        sys.exit('not a module of this folder: ' + module)
    L, part = find(m.group(1)), m.group(2)
    path = os.path.join(home, PFX, m.group(1) + part + '.lean')
    os.makedirs(os.path.dirname(path), exist_ok=True)

    def put(text):
        with open(path, 'w', encoding='utf-8') as f:
            f.write(text)
    if part != 'RecV1':
        return put(ch_text(L, int(m.group(3))) if m.group(3) else sep_text(L, int(m.group(4))) if m.group(4) else z_text(L) if part == 'ZV1' else base_text(L))
    with tempfile.TemporaryDirectory(prefix='leaf_') as work:
        for k in os.environ.get('SETTINGS') or L.setting + ''.join(x for x in 'ABCD' if x not in L.setting):
            try:
                text = rec_text(L, numbers(L, k, work))
            except RuntimeError as e:       # a kernel that this processor does not have
                sys.stderr.write('%s: setting %s: %s\n' % (module, k, e))
                continue
            put(text)
            if hashlib.sha256(text.encode()).hexdigest()[:16] == L.digits:
                return
            sys.stderr.write('%s: setting %s gives other last digits than ours\n' % (module, k))
    return 3                                    # a text is written, but not with the published sum


def main():
    if sys.argv[1] != '--many':
        return write(*sys.argv[1:3]) or 0
    with open(sys.argv[2]) as f:
        names = f.read().split()
    slow = [n for n in names if n.endswith('RecV1')]
    for n in names:
        if not n.endswith('RecV1'):
            write(n, sys.argv[3])
    with ThreadPoolExecutor(max(1, int(os.environ.get('LANES') or len(os.sched_getaffinity(0))) // int(os.environ.get('PROCESSES') or 1))) as pool:
        return max(pool.map(lambda n: write(n, sys.argv[3]) or 0, slow), default=0)


if __name__ == '__main__':
    sys.exit(main())
