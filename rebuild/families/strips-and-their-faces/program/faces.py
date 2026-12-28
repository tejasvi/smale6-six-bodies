"""faces.py: the Lean texts about the faces of a strip: chains of interval Newton steps that end with an empty box (no solution there) or inside of a tile

  E3F1D_<piece>       the faces of the square of h                      (a chain may end inside of a tile of the column that goes on from the strip)
  E3FAD_<piece>       the faces of the box of the unknown Y0
  AL2E3KF<piece>..    both together for a strip that has no column: ..D the chains, ..P<j> the tests, without a letter what follows; or all of it in one file"""
from runs import chain
HEAD = 'set_option autoImplicit false\nset_option maxHeartbeats 40000000\nset_option maxRecDepth 200000\nset_option Elab.async false\n'
OPEN = 'open HpureE3Zone2 Complex WallCE WallE1 WallGen WallGenP WallGenPInt WallGenPIntK WallTube WallTube2 %sWallTube1D WallTubeLoc WallTubeE3AL2 WallE3Union%s'
OPEN_K = 'open HpureE3Zone2 Complex WallCE WallE1 WallGen WallGenP WallGenPInt WallTube WallTube2 WallTube1D WallTubeLoc WallGenPIntK'
row = lambda v: '[' + ', '.join('(%d)' % x for x in v) + ']'
pairs = lambda v: list(zip(v, v[1:]))

def border_h(S, x2, re, im):
    """the parts of the four faces of the square of h: (interval of x2, box of h, box of Y0), low and high side in turn; first the faces at the ends of the real part"""
    h, u = S['hB'], tuple(S['Ku'])
    return [((*x, 0, 0), (h[s], h[s], *c), u) for x in pairs(x2) for c in pairs(im) for s in (0, 1)], [((*x, 0, 0), (*c, h[s], h[s]), u) for x in pairs(x2) for c in pairs(re) for s in (2, 3)]

def border_u(S, x2, re, im, ure, uim):
    """the same for the four faces of the box of Y0; there h runs through all parts of its square"""
    u = S['Ku']; cells = lambda cut, side: [((*x, 0, 0), (*p, *q), (u[s], u[s], *c) if s < 2 else (*c, u[s], u[s])) for x in pairs(x2) for c in pairs(cut) for p in pairs(re) for q in pairs(im) for s in side]
    return cells(uim, (0, 1)), cells(ure, (2, 3))

def chains(S, groups, steps, fix, tell):
    """for every group of parts the list of its chains: (text, ends with the empty box).  steps: their lengths, one after the other through all groups"""
    out, n = [], 0
    for g in groups:
        out.append([chain([(S['cuts'][0], S['cuts'][-1], 0, 0), u] + [tuple(k) for k in S['Kc']], x, h, steps[n + i], fix.get(n + i, {}), tell and (lambda k, q, i=n + i: tell(i, k, q))) for i, (x, h, u) in enumerate(g)]); n += len(g)
    return out

def lists(name, C): return ['noncomputable def %s_%d : List LStep := %s' % (name, i, c) for i, (c, _) in enumerate(C)] + ['noncomputable def %s : List (List LStep) := [%s]' % (name, ', '.join('%s_%d' % (name, i) for i in range(len(C))))]

def f1d(box, S, column, tiles, x2, re, im, re_to, im_to, steps, fix, tell=None):
    """tiles: (arm, tile); x2, re, im: where x2, the real and the imaginary part of h are cut; re_to, im_to: 0, or 1 + the number of the tile in which the chain ends"""
    D = 'E3F1D_' + box; A, B = chains(S, border_h(S, x2, re, im), steps, fix, tell)
    for (_, empty), to in zip(A + B, list(re_to) + list(im_to)): assert empty == (to == 0)
    L = ['import WallE3UnionF_c25kp_v1', 'import WE3P' + box] + ['import E3UD_%s_%s' % (column, a) for a in sorted({a for a, _ in tiles})] + ['', HEAD]
    L += ['/-! %s (c25kp, e3tube/py/e3f1_emit_v1.py): (F1) face data of the E3 union piece `WE3P%s.P0.S` + tube tiles: target tiles `Ts` (column' % (D, box), 'tiles crossing the strip h box boundary, by name), per x2 cell x h-side cell a `WallTubeLoc.runL` run of `TE3` (target 0 = exclusion,',
          't + 1 = tile t), cut lists x2c %d / hre %d / him %d. -/' % (len(x2) - 1, len(re) - 1, len(im) - 1), '', 'namespace ' + D, OPEN % ('WallTube3 ', 'F'), '', 'noncomputable def Ts : List TTile := [%s]' % ', '.join('E3UD_%s_%s.%s' % (column, a, t) for a, t in tiles)]
    L += lists('RR', A) + ['def reT : List ℕ := [%s]' % ', '.join(map(str, re_to))] + lists('IR', B) + ['def imT : List ℕ := [%s]' % ', '.join(map(str, im_to))]
    return '\n'.join(L + ['noncomputable def FF : FFaces := ⟨%s, %s, %s, reT, RR, imT, IR⟩' % (row(x2), row(re), row(im)), '', 'end ' + D, '']) + '\n'

def fad(box, S, x2, re, im, ure, uim, steps, fix, tell=None):
    D = 'E3FAD_' + box; A, B = chains(S, border_u(S, x2, re, im, ure, uim), steps, fix, tell); assert all(e for _, e in A + B)
    L = ['import WallE3UnionA_c25kp_v1', 'import WE3P' + box, '', HEAD, '/-! %s (c25kp, e3tube/py/e3fa_emit_v1.py): Ku-side face runs (KFacesU) of the pinned E3 strip `WE3P%s.P0.S` (TSys2 TE3), cut lists' % (D, box),
         'x2c %d / hre %d / him %d / ure %d / uim %d; every run excludes. -/' % tuple(len(v) - 1 for v in (x2, re, im, ure, uim)), '', 'namespace ' + D, OPEN % ('', 'A'), ''] + lists('RuRe', A) + lists('RuIm', B)
    return '\n'.join(L + ['noncomputable def FU : KFacesU := ⟨%s, RuRe, RuIm⟩' % ', '.join(map(row, (x2, re, im, ure, uim))), '', 'end ' + D, '']) + '\n'

def kf(box, S, each, x2, re, im, ure, uim, steps, fix, tell=None, chains_too=True):
    """name -> text of all files AL2E3KF<box>..; each: how many tests a file ..P<j> has, 0: everything in one file.  chains_too=False leaves out the file with the chains"""
    M, P = 'AL2E3KF' + box, 'WE3P%s.P0' % box; nx, na = len(x2) - 1, len(re) - 1; cuts = 'cut lists x2c %d / hre %d / him %d / ure %d / uim %d.' % tuple(len(v) - 1 for v in (x2, re, im, ure, uim)); T = 'WallTubeE3AL2.TE3'; out = {}; D = []
    if chains_too or not each:
        C = chains(S, border_h(S, x2, re, im) + border_u(S, x2, re, im, ure, uim), steps, fix, tell); assert all(e for g in C for _, e in g)
        for name, g in zip(('RhRe', 'RhIm', 'RuRe', 'RuIm'), C): D += lists(name, g) + ['']
        D.append('noncomputable def KF : KFaces := ⟨%s, RhRe, RhIm, RuRe, RuIm⟩' % ', '.join(map(row, (x2, re, im, ure, uim))))
    whole = ['theorem KF_ok : chkKFaces %s %s.S KF = true :=' % (T, P), '  chkKFaces_of_parts %s %s.S KF %d rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)' % (T, P, nx), '    (by decide +kernel) (by decide +kernel) (fun a2 ha2 => by', '      interval_cases a2'] + ['      · exact KF_x2_%d' % a for a in range(nx)]
    whole[-1] += ')'
    whole += ['', '/-- **interior of every chart zero of the strip** (PieceFacts.int input) -/', 'theorem hint (x2 x3 : ℝ) (hx2 : CBMem %s.S.x2B (x2 : ℂ))' % P, '    (hx3lo : (%s.S.cuts3.getD 0 0 : ℝ) / scR ≤ x3) (hx3hi : x3 ≤ (%s.S.cuts3.getD (%s.S.cuts3.length - 1) 0 : ℝ) / scR)' % (P, P, P),
              '    (h : ℂ) (Y : Fin 6 → ℂ) (hh : CBMem %s.S.hB h) (hY : %s.S.inK Y) (hG : ∀ r, WallE3PAL2.C3P.G x2 x3 h Y r = 0) :' % (P, P), '    h ∈ interior (rect %s.S.hB) ∧ Y ∈ interior %s.S.Kset :=' % (P, P),
              '  pstrip%d_hintK WallE3PAL2.C3P WallE3PAL2.C3P_good %s %s_good %s_F %s %s_ok %s_int KF KF_ok' % (S['mode'], T, T, T, P, P, P), '    x2 x3 hx2 hx3lo hx3hi h Y hh hY hG', '', 'end ' + M, '', '#print axioms %s.hint' % M]
    if not each:
        L = ['import WallGenPIntK_h4s2port_v1', 'import WallTubeE3AL2_v1', 'import WE3P' + box, '', HEAD, '/-! %s (hpAL2, e3lim/py/e3_kfaces_emit_v1.py): Krawczyk face exclusions (h4s2port WallGenPIntK) for the pinned E3 strip `%s`:' % (M, P), 'every chart zero (h in hB, Y in K) at a strip point has `h ∈ interior (rect hB)` and `Y ∈ interior Kset` (`hint`).',
             'Runs of the TSys2 `%s` (params (x2, h), unknowns (x3, Y)), %s  Std axioms only. -/' % (T, cuts), '', 'namespace ' + M, OPEN_K, ''] + D + ['']
        return {M: '\n'.join(L + ['theorem KF_x2_%d : chkX2 %s %s.S KF %d = true := by decide +kernel' % (a, T, P, a) for a in range(nx)] + [''] + whole) + '\n'}
    if chains_too: out[M + 'D'] = '\n'.join(['import WallGenPIntK_h4s2port_v1', 'import WallTubeE3AL2_v1', 'import AL2E3KFSplitV1', 'import WE3P' + box, '', HEAD, '/-! %sD (hpAL2, e3lim/py/e3_kfaces_emit_v2.py): Krawczyk face runs of the pinned E3 strip `%s` (TSys2 `%s`),' % (M, P, T), cuts + ' -/', '', 'namespace ' + M, OPEN_K, ''] + D + ['', 'end ' + M, '']) + '\n'
    tests = []
    for x in range(nx):
        tests += [('KF_h%s_%d' % (q, x), 'kH%s' % Q, '%d' % x) for q, Q in (('re', 'Re'), ('im', 'Im'))] + [('KF_u%s_%d_%d' % (q, x, a), 'kU%s1' % Q, '%d %d' % (x, a)) for a in range(na) for q, Q in (('re', 'Re'), ('im', 'Im'))]
    n = (len(tests) + each - 1) // each
    for j in range(n): out['%sP%d' % (M, j)] = '\n'.join(['import %sD' % M, '', HEAD, '/-! %sP%d (hpAL2, e3lim/py/e3_kfaces_emit_v2.py): face-run part decides. -/' % (M, j), '', 'namespace ' + M, OPEN_K, ''] + ['theorem %s : AL2E3KFSplit.%s %s %s.S KF %s = true := by decide +kernel' % (a, f, T, P, w) for a, f, w in tests[each * j:each * j + each]] + ['', 'end ' + M, '']) + '\n'
    L = ['import %sP%d' % (M, j) for j in range(n)] + ['', HEAD, '/-! %s (hpAL2, e3lim/py/e3_kfaces_emit_v2.py): Krawczyk face exclusions (h4s2port WallGenPIntK) for the pinned E3 strip `%s`:' % (M, P), 'every chart zero (h in hB, Y in K) at a strip point has `h ∈ interior (rect hB)` and `Y ∈ interior Kset` (`hint`); the face decides', 'are split into %d parts (AL2E3KFSplitV1).  Std axioms only. -/' % len(tests), '', 'namespace ' + M, OPEN_K, '']
    for x in range(nx):
        L += ['theorem KF_x2_%d : chkX2 %s %s.S KF %d = true :=' % (x, T, P, x), '  AL2E3KFSplit.chkX2_of_split _ _ _ _ KF_hre_%d KF_him_%d' % (x, x)]
        for q in ('re', 'im'): L += ['    (fun a ha => by', '      have hn : nOf KF.hre = %d := rfl' % na, '      rw [hn] at ha', '      interval_cases a', '      exacts [%s])' % ', '.join('KF_u%s_%d_%d' % (q, x, a) for a in range(na))]
        L.append('')
    out[M] = '\n'.join(L + whole) + '\n'; return out
