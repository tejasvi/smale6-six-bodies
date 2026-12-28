"""strips.py: the Lean text of a file WE3P<piece>: a strip, that is the numbers of the boxes that hold its solutions, and the tests of these numbers"""
box = lambda b: 'CBall.mk (%d) (%d) (%d) (%d)' % tuple(b)
row = lambda r: '[' + ', '.join('(%d)' % x for x in r) + ']'
def strip(p):
    P, S = p['name'], p['name'] + '.S'; M, N = len(p['cuts']) - 1, len(p['ucuts']) - 1; K, BX, ST = ('chkPK4', 'chkBoxG C3P.toChart', 'chkPStrip4') if p['mode'] == 4 else ('chkPK2', 'chkBoxD C3P', 'chkPStrip2')
    pair = lambda r: '[' + ', '.join('((%d), (%d))' % (r[i], r[i + 1]) for i in range(0, len(r), 2)) + ']'
    L = ['def %s_x%d : WBoxD := ⟨[%s], %s, %d, %d, [%s]⟩' % (P, i, ', '.join(map(pair, R)), row(d), a, b, ', '.join(map(row, w))) for i, (R, d, a, b, w) in enumerate(p['boxes'])]
    pins = ['⟨%d, ((%d), (%d)), %d, %d, %d, %d⟩' % tuple(q) for q in p['pins']]; n = len(pins) // (M * N)
    pins = ['[' + ', '.join(pins[i:i + n]) + ']' for i in range(0, len(pins), n)]
    L += ['def %s : WStrip2 where' % P, '  S := {', '    x2B := CBall.mk (%d) (%d) 0 0' % tuple(p['x2B'][:2]), '    cuts3 := ' + row(p['cuts']), '    hB := ' + box(p['hB']), '    Ku := ' + box(p['Ku']), '    ucuts := ' + row(p['ucuts']), '    Kc := [%s]' % ', '.join(map(box, p['Kc'])),
          '    pins := [%s]' % ', '.join(pins), '    boxes := [%s] }' % ', '.join('%s_x%d' % (P, i) for i in range(len(p['boxes']))), '  ex := [%s]' % ', '.join('true' if e else 'false' for e in p['ex']), '', 'theorem %s_h : chkHdr %s = true := by decide +kernel' % (P, S)]
    L += ['theorem %s_p%d_%d : chkPinKJP C3P %s %d %d = true := by decide +kernel' % (P, k, j, S, k, j) for k in range(M) for j in range(N)]
    for k in range(M):
        if p['ex'][k]: L.append('theorem %s_k%d : %s C3P %s %d = true := by decide +kernel' % (P, k, K, P, k)); continue
        L += ['theorem %s_b%d_%d_%d : %s (%s.box %d %d %d) = true := by decide +kernel' % (P, k, i, j, BX, S, k, i, j) for i in range(N) for j in range(N)]
        L += ['theorem %s_k%d : %s C3P %s %d = true :=' % (P, k, K, P, k), "  %s_of_boxes C3P %s %d %d (by decide +kernel) (by decide +kernel) (fun j hj j' hj' => by" % (K, P, k, N), "    interval_cases j <;> interval_cases j'", '    exacts [%s])' % ', '.join('%s_b%d_%d_%d' % (P, k, i, j) for i in range(N) for j in range(N))]
    L += ['theorem %s_ok : %s C3P %s = true :=' % (P, ST, P), '  %s_of_parts C3P %s %d %d (by decide +kernel) (by decide +kernel) %s_h' % (ST, P, M, N, P), '    (fun k hk j hj => by', '      interval_cases k <;> interval_cases j', '      exacts [%s])' % ', '.join('%s_p%d_%d' % (P, k, j) for k in range(M) for j in range(N)),
          '    (fun k hk => by', '      interval_cases k', '      exacts [%s])' % ', '.join('%s_k%d' % (P, k) for k in range(M)), 'theorem %s_int : chkInterior %s = true := by decide +kernel' % (P, S), '']
    return L
def text(name, strips):
    L = ['import WallE3PAL2_v1', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 4000000', 'set_option Elab.async false', '', '/-! %s (hpAL2, wall/py/e3wall_pemit_v2.py): E3 pinned wall strips (C3P), `P<k>_ok` and `P<k>_int`. -/' % name, '', 'namespace ' + name, 'open HpureE3Zone2 WallE1 WallGen WallGenP WallE3PAL2', '']
    for p in strips: L += strip(p)
    return '\n'.join(L + ['end ' + name, ''] + ['#print axioms %s.%s_%s' % (name, p['name'], x) for p in strips for x in ('ok', 'int')]) + '\n'
