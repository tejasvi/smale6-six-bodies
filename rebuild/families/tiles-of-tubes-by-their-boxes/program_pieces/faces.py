"""faces.py: the short files about the faces of a strip: E3F1P<j>, E3F1 (the faces in h) and E3FAP<j>, E3FA (the faces in the unknown Y0); all that varies is the name of the piece and the numbers of cuts"""
HEAD = 'set_option autoImplicit false\nset_option maxHeartbeats 40000000\nset_option maxRecDepth 200000\nset_option Elab.async false\n'
OPEN = 'open HpureE3Zone2 Complex WallCE WallE1 WallGen WallGenP WallGenPInt WallGenPIntK WallTube WallTube2 %sWallTube1D WallTubeLoc WallTubeE3AL2 WallE3Union%s'

def cases(space, var, bound, n, leaf):
    """match on a number below n"""
    return ['%smatch %s, %s with' % (space, var, bound)] + ['%s| %d, _ =>%s' % (space, v, leaf(v)) for v in range(n)] + ['%s| n + %d, h => exact absurd h (by omega)' % (space, n)]

def parts(kind, box, cells):
    """the files with the single tests, four a file; cells: (name, statement).  And which file holds which name"""
    P = 'E3%sP' % kind; data = 'E3%sD_%s' % (kind, box); what = {'F1': '(c25kp, e3f1_emit_v1.py): (F1) part decides of', 'FA': '(c25kp, e3fa_emit_v1.py): Ku-side part decides of'}[kind]; out = {}
    for j in range(0, len(cells), 4):
        m = '%s%d_%s' % (P, j // 4, box); out[m] = 'import %s\n\n%s\n/-! %s %s %s. -/\n\nnamespace %s\n%s\n\n%s\n\nend %s\n\n' % (data, HEAD, m, what, data, m, OPEN % (('WallTube3 ', 'F') if kind == 'F1' else ('', 'A')), '\n'.join('theorem %s : (%s) = true := by decide +kernel' % c for c in cells[j:j + 4]), m)
    return out, {c[0]: '%s%d_%s.%s' % (P, i // 4, box, c[0]) for i, c in enumerate(cells)}

def f1(box, nx, nre, nim):
    D, S = 'E3F1D_' + box, 'WE3P%s.P0.S' % box
    def cell(q, x, b):                       # q = re: the two faces at the ends of the real part of h, b counts the cuts of the imaginary part; q = im: the other way round
        r, R = ('re', 'iRe') if q == 're' else ('im', 'iIm')
        return ' && '.join('chkCell %s.Ts %s (xCell %s.FF %d) (%sCell %s.FF %s.hB.%s%s %d) (%s.FF.%sT.getD (%s %s.FF %d %d %d) 0) (%s.FF.%sR.getD (%s %s.FF %d %d %d) [])' % (D, S, D, x, r, D, S, r, e, b, D, r, R, D, x, b, i, D, r, R, D, x, b, i) for i, e in enumerate(('Lo', 'Hi')))
    out, of = parts('F1', box, [('p%s_%d_%d' % (q, x, b), cell(q, x, b)) for x in range(nx) for q, n in (('re', nim), ('im', nre)) for b in range(n)]); M = 'E3F1_' + box
    L = ['import ' + m for m in out] + ['', HEAD, '/-! %s (c25kp, e3f1_emit_v1.py): the (F1) face check `chkFFaces Ts S FF = true` of the E3 union `%s` + tube tiles (`hF`), from' % (M, S), 'the part decides (one per x2 cell and face pair). Feeds WallE3UnionF.f1. -/', '', 'namespace ' + M, OPEN % ('WallTube3 ', 'F'), '']
    for x in range(nx):
        L += ['theorem fx_%d : chkFX %s.Ts %s %s.FF %d = true := by' % (x, D, S, D, x), '  unfold chkFX', '  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]', '  refine ⟨fun b hb => ?_, fun a ha => ?_⟩']
        for v, cut, n, q in (('b', 'him', nim, 're'), ('a', 'hre', nre, 'im')):
            L += ['  · have e : nOf %s.FF.%s = %d := rfl' % (D, cut, n), '    have h%s2 : %s < %d := e ▸ List.mem_range.1 h%s' % (v, v, n, v)] + cases('    ', v, 'h%s2' % v, n, lambda i: ' exact ' + of['p%s_%d_%d' % (q, x, i)])
    L += ['theorem hF : chkFFaces %s.Ts %s %s.FF = true :=' % (D, S, D), '  chkFFaces_of_parts %s.Ts %s %s.FF %d%s' % (D, S, D, nx, ' (by decide +kernel)' * 4)] + whole(nx, 'fx') + ['', 'end ' + M, '', '#print axioms %s.hF' % M, '']
    out[M] = '\n'.join(L) + '\n'; return out

def whole(nx, name):
    return ['    (fun a2 ha2 => match a2, ha2 with'] + ['      | %d, _ => %s_%d' % (x, name, x) for x in range(nx)] + ['      | n + %d, h => absurd h (by omega))' % nx]

def fa(box, nx, nre, nim, ure, uim):
    D, S = 'E3FAD_' + box, 'WE3P%s.P0.S' % box; K = '(toKF %s.FU)' % D
    def cell(q, x, c, a, b):
        r, s, R, I = ('re', 'uSideRe', 'uReR', 'iURe') if q == 'r' else ('im', 'uSideIm', 'uImR', 'iUIm')
        return ' && '.join('runL TE3 (cellX %s %d) (hCell %s %d %d) eT (W0u %s (%s %s %s.Ku.%s%s %d)) (%s.FU.%s.getD (%s %s %d %d %d %d %d) [])' % (K, x, K, a, b, S, s, K, S, r, e, c, D, R, I, K, x, c, a, b, i) for i, e in enumerate(('Lo', 'Hi')))
    out, of = parts('FA', box, [('pu%s_%d_%d_%d_%d' % (q, x, c, a, b), cell(q, x, c, a, b)) for x in range(nx) for q, n in (('r', uim), ('i', ure)) for c in range(n) for a in range(nre) for b in range(nim)]); M = 'E3FA_' + box
    L = ['import ' + m for m in out] + ['', HEAD, '/-! %s (c25kp, e3fa_emit_v1.py): the Ku-side face check `chkKFacesU TE3 S FU = true` of `%s` (`hFU`), from the part decides.' % (M, S), 'Feeds WallE3UnionA.fa. -/', '', 'namespace ' + M, OPEN % ('', 'A'), '']
    for x in range(nx):
        L += ['theorem ux_%d : chkX2U TE3 %s %s.FU %d = true := by' % (x, S, D, x), '  unfold chkX2U', '  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]', '  refine ⟨fun c hc => ?_, fun c hc => ?_⟩']
        for cut, n, q in (('uim', uim, 'r'), ('ure', ure, 'i')):
            for v, w, m, e, sp in (('c', cut, n, 'e1', '  · '), ('a', 'hre', nre, 'e2', '    '), ('b', 'him', nim, 'e3', '    ')):
                if v != 'c': L.append('    rw [List.all_eq_true]; intro %s h%s' % (v, v))
                L += ['%shave %s : nOf (toKF %s.FU).%s = %d := rfl' % (sp, e, D, w, m), '    have h%s2 : %s < %d := %s ▸ List.mem_range.1 h%s' % (v, v, m, e, v)]
            L += cases('    ', 'c', 'hc2', n, lambda c: '\n' + '\n'.join(cases('      ', 'a', 'ha2', nre, lambda a: '\n' + '\n'.join(cases('        ', 'b', 'hb2', nim, lambda b: ' exact ' + of['pu%s_%d_%d_%d_%d' % (q, x, c, a, b)])))))
    L += ['theorem hFU : chkKFacesU TE3 %s %s.FU = true :=' % (S, D), '  chkKFacesU_of_parts TE3 %s %s.FU %d%s' % (S, D, nx, ' (by decide +kernel)' * 6)] + whole(nx, 'ux') + ['', 'end ' + M, '', '#print axioms %s.hFU' % M, '']
    out[M] = '\n'.join(L) + '\n'; return out
