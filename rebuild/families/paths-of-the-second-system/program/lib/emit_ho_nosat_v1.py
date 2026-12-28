import sys, json, os
sys.set_int_max_str_digits(0)
CH, ROOT, PRE, PROG = (sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4])
meta = json.load(open(CH + '/meta.json'))
boxes = [json.loads(l) for l in open(CH + '/boxes.jsonl')]
B = 1 << 512
n, m, q = (meta['n'], meta['m'], meta['q'])
sysname = meta['sys'].split('/')[-1]
assert all((boxes[k]['cg'] - boxes[k]['hN'] == boxes[k + 1]['cg'] + boxes[k + 1]['hN'] for k in range(len(boxes) - 1))), 'boxes not consecutive in decreasing c'
d = os.path.join(ROOT, *PRE.split('.'))
os.makedirs(d, exist_ok=False)
NS_ = 'RouteC.' + PRE.replace('.', '_')

def z(v):
    return 2 * v if v >= 0 else -2 * v - 1

def lop(o):
    t = o[0]
    if t == 'var':
        return 'Op.var %d' % o[1]
    if t == 'cst':
        return 'Op.cst %d' % (B + o[1])
    if t in ('add', 'sub', 'mul'):
        return 'Op.%s %d %d' % (t, o[1], o[2])
    if t == 'neg':
        return 'Op.neg %d' % o[1]
    if t == 'smul':
        return 'Op.smul %d %d' % (o[1], o[2])
    raise ValueError(o)

def nl(xs):
    return '[' + ', '.join(map(str, xs)) + ']'
PNS = 'RouteC.' + PROG.replace('.', '_')
ptext = '\n'.join(['import RC.HOPackDefs4', 'import RC.HOSatDefs4', '', '/-! partc4 high-order program (shared, version 4): %s -/' % sysname, '', 'namespace %s' % PNS, '', 'open RouteC', '', 'def prog : List Op := [' + ',\n  '.join((lop(o) for o in meta['ops'])) + ']', '', 'def outs : List Nat := ' + nl(meta['outs']), '', 'end %s' % PNS, ''])
ppath = os.path.join(ROOT, *PROG.split('.')) + '.lean'
if os.path.exists(ppath):
    assert open(ppath).read() == ptext, 'existing program module differs: ' + ppath
else:
    os.makedirs(os.path.dirname(ppath), exist_ok=True)
    open(ppath, 'x').write(ptext)

def pack(L):
    W = max(8, (max(L).bit_length() + 7) // 8 * 8)
    N = 0
    for x in reversed(L):
        N = N << W | x
    return (W, N)
for k, b in enumerate(boxes):
    Pflat = [z(v) for row in b['Pg'] for v in row]
    Yflat = [z(b['Yg'][kk][i][j]) for i in range(n) for j in range(n) for kk in range(q + 1)]
    WP, Pp = pack(Pflat)
    WY, Yp = pack(Yflat)
    open(os.path.join(d, 'Box%d.lean' % k), 'x').write('\n'.join(['import %s' % PROG, '', '/-! box %d: c~ = %d / 2^128, h = %d / 2^128 (packed data; version 4) -/' % (k, b['cg'], b['hN']), '', 'namespace %s.B%d' % (NS_, k), '', 'open RouteC %s' % PNS, '', 'noncomputable section', '', 'def Pp : Nat := %d' % Pp, '', 'def Yp : Nat := %d' % Yp, '', 'def r : List Nat := ' + nl(b['r']), '', 'def K : List Nat := ' + nl(b['K']), '', 'def b : HBox := decHBp %d %d %d %d %d %d Pp r %d Yp K' % (n, m, q, B + b['cg'], b['hN'], WP, WY), '', 'set_option profiler true in', 'theorem box_ok : chkHB %d %d %d prog outs b = true := by decide +kernel' % (n, m, q), '', 'end', '', 'end %s.B%d' % (NS_, k), '']))
N = len(boxes)
names = ['B%d.b' % k for k in range(N)]
alts = ' | '.join(['rfl'] * N)
win = ['import RC.HOChainC4\n' + '\n'.join(('import %s.Box%d' % (PRE, k) for k in range(N))), '', '/-! partc4 high-order window (version 4, %s, no saturation layer): branch %s, c from %s down to %s, %d boxes (m %d, q %d) -/' % (sysname, meta['branch'], meta['c0'], meta['c1'], N, m, q), '', 'namespace %s' % NS_, '', 'open RouteC %s' % PNS, '', 'noncomputable def bs : List HBox := [' + ', '.join(names) + ']', '', 'theorem pairs_ok : chkPairsHb bs = true := by decide +kernel', '', 'theorem all_ok : ∀ x ∈ bs, chkHB %d %d %d prog outs x = true := by' % (n, m, q), '  intro x hx', '  simp only [bs, List.mem_cons, List.mem_nil_iff, or_false] at hx', '  rcases hx with ' + alts] + ['  · exact B%d.box_ok' % k for k in range(N)] + ['', '/-- Every `c` of the window has a zero of the (realified) system in the `K`-region of a covering box, unique in its', '`r`-region. -/', 'theorem window (c : ℝ) (h1 : cLoH %s ≤ c) (h2 : c ≤ cHiH B0.b) :' % names[-1], '    ∃ x ∈ bs, cLoH x ≤ c ∧ c ≤ cHiH x ∧', '      ∃ z : Fin %d → ℝ, InRegion %d x x.K c z ∧ (∀ j : Fin %d, sysF (%d + 1) prog outs j (ext %d z c) = 0) ∧' % (n, n, n, n, n), "        ∀ z' : Fin %d → ℝ, InRegion %d x x.r c z' → (∀ j : Fin %d, sysF (%d + 1) prog outs j (ext %d z' c) = 0) → z' = z :=" % (n, n, n, n, n), '  windowHb (by norm_num) (by norm_num) B0.b [' + ', '.join(names[1:]) + '] all_ok (chkPairsHb_chn _ _ pairs_ok) c', '    (by simpa using h1) h2', '', '#print axioms window', '', 'end %s' % NS_, '']
open(os.path.join(d, 'Window.lean'), 'x').write('\n'.join(win))
print('wrote', d, N, 'boxes')
