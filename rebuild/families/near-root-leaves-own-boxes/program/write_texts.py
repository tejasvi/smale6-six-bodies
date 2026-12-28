#!/usr/bin/env python3
import gzip, json, os, sys
HD = 'set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'

HEAD = os.environ.get('HEAD_WORD', 'emit_mrnb_v14.py')

def stop(m):
    print('EMIT_NO', m)
    sys.exit(3)

def hexlit(h):
    h = '%x' % h if isinstance(h, int) else h[2:] if h.startswith('0x') else h
    return '(nathex%% "%s")' % h

def pair(p):
    return '(%s, %s)' % (hexlit(p[0]), hexlit(p[1]))

def nl(n):
    return '(nat_lit %d)' % int(n)

def il(z):
    z = int(z)
    return '(Int.ofNat (nat_lit %d))' % z if z >= 0 else '(Int.negSucc (nat_lit %d))' % (-z - 1)

def zl(xs):
    return '[' + ', '.join((il(x) for x in xs)) + ']'

def nlist(xs):
    return '[' + ', '.join((nl(x) for x in xs)) + ']'

def ke(e):
    t = e[0]
    if t == 'out':
        return '(.out %d)' % int(e[1])
    if t == 'conj':
        return '(.conj %s)' % ke(e[1])
    if t == 'mul':
        return '(.mul %s %s)' % (ke(e[1]), ke(e[2]))
    raise ValueError('KE ' + repr(e))

def ka(a):
    t = a[0]
    if t == 'ge':
        return '.ge %s %d' % (ke(a[1]), int(a[2]))
    if t == 'lt':
        return '.lt %s %s %d %d' % (ke(a[1]), ke(a[2]), int(a[3]), int(a[4]))
    if t in ('imNe', 'reNeg', 'reNegS'):
        return '.%s %s' % (t, ke(a[1]))
    if t == 'ltQ':
        return '.ltQ %s %s %d %d %d' % (ke(a[1]), ke(a[2]), int(a[3]), int(a[4]), int(a[5]))
    raise ValueError('KA ' + repr(a))

def tubec(r):
    cen = ', '.join((pair(p) for p in r['cen']))
    rad = ', '.join((str(int(x)) for x in r['rad']))
    Y = ', '.join(('[' + ', '.join((pair(p) for p in row)) + ']' for row in r['Y']))
    seed = ', '.join((pair(p) for p in r.get('seed') or []))
    atoms = ', '.join((ka(a) for a in r.get('atoms') or []))
    keys = ', '.join(('(%s, %s, %s, %s)' % (hexlit(q[0]), hexlit(q[1]), nl(q[2]), nl(q[3])) for q in r.get('keys') or []))
    return '⟨%d, [%s], [%s], [%s], [%s], [%s], [%s]⟩' % (int(r['kind']), cen, rad, Y, seed, atoms, keys)

def qp(q):
    if q[0] == 'c':
        return '(.c %s %s)' % (il(q[1]), il(q[2]))
    if q[0] == 'a':
        return '(.add %s %s)' % (qp(q[1]), qp(q[2]))
    return '(.mulx %d %s)' % (q[1], qp(q[2]))

def far(a, b):
    dx, dy, r = (a[0] - b[0], a[1] - b[1], a[2] + b[2])
    return dx * dx + dy * dy > r * r

def lib(d):
    p = os.path.dirname(os.path.abspath(__file__))
    if p not in sys.path:
        sys.path.insert(0, p)
    import npk_mr_v3 as MR, ptmc1_rb_v2 as RB2
    L = MR.L
    B = L.B
    L.ly = B.Lay(3, d['layout']['d'], 60, 184)
    iv = lambda x: int(x, 16) if isinstance(x, str) and x[:2] in ('0x', '0X') else int(x)
    return (MR, RB2, B, L.ly, RB2.kept_of(L.ly), iv)

def xihull(d):
    MR, RB2, B, ly, kept, iv = lib(d)
    WH = []
    for c in d['wclasses']:
        M = []
        for x in c['leaves']:
            a, b = (RB2.dec_comp(ly, kept, iv(v)) for v in x['rec']['cen'][2])
            m, g = B.mk(ly, a, b)
            r = iv(x['rec']['rad'][2])
            p, q = (B.dig0(ly, a), B.dig0(ly, b))
            if not g:
                stop('centre 2 of class %s' % c['census'])
            M.append((m, r, (p, q, MR.near(m, (B.cst(p, q), True), r))))
        X = [t[2] for t in M]
        if len(X) == 1:
            WH.append(X[0])
            continue
        p = ((max((h[0] + h[2] for h in X)) + min((h[0] - h[2] for h in X))) // 2, (max((h[1] + h[2] for h in X)) + min((h[1] - h[2] for h in X))) // 2)
        WH.append((p[0], p[1], max((MR.near(m, (B.cst(*p), True), r) for m, r, _ in M))))
    d['whull'] = WH
    d['wbad'] = [[i, j] for i in range(len(WH)) for j in range(i + 1, len(WH)) if not far(WH[i], WH[j])]

def wpoly(d):
    MR, RB2, B, ly, kept, iv = lib(d)
    X = [c['leaves'][0] for c in d['wclasses']]
    out = []
    km = lambda x, k: (lambda q: (RB2.dec_comp(ly, kept, iv(q[0])), RB2.dec_comp(ly, kept, iv(q[1])), iv(q[2]), iv(q[3])))(x['rec']['keys'][k])
    for i in range(len(X)):
        for j in range(i + 1, len(X)):
            k = next((k for k in (5, 7, 8, 9) if far(X[i]['ks'][k], X[j]['ks'][k]) or B.loGt(ly, B.sub(km(X[i], k), km(X[j], k)), 0)), None)
            if k is not None:
                out.append([i, j, k])
    if len(out) == len(X) * (len(X) - 1) // 2:
        d['wold'] = out
        d['wbad'] = []

def oblprep(d, OBL):
    if not OBL:
        return
    for p in OBL:
        if 'HOs' not in p['obl']:
            p['obl'].update(HOs=[p['obl']['HO']], ruleO=[p['obl']['ruleO']])
        if p['obl'].get('miss') or any((z['tree'] is None for z in p['obl']['slabs'])):
            stop('oblique tree of the pair %s not complete' % [d['classes'][p[x]]['census'] for x in ('a', 'b')])
        p.update(Ha=None, Hb=None, use=[[], []], tree=['OBL'], boxes=list(p['obl']['boxes']), rules={b: p['rules'].get(b) or p['obl']['rules'][b] for b in p['obl']['boxes']})
    need = max([int(d['rW'])] + [int(p['obl']['need']) for p in OBL])
    iv = lambda v: int(v[0]) if isinstance(v, list) else int(v)
    k = [int(q) for q, v in d['utubes'].items() if iv(v['rad']) >= need]
    if not k:
        stop('no u-tube with radius >= %.3g, which the oblique leaves need' % (need / 2 ** 60))
    d['rW'] = need
    if iv(d['utubes'][str(d['u_k'])]['rad']) < need:
        d['u_k'] = str(max(k))

def main():
    js, root = sys.argv[1:3]
    d = json.load(gzip.open(js, 'rt') if js.endswith('.gz') else open(js))
    LAY, deg = (d['layout']['name'], int(d['layout']['d']))
    nch = int(sys.argv[3]) if len(sys.argv) > 3 else {6: 60, 8: 30}.get(deg, 30)
    lab, rt, tag = (d['lab'], str(d['root']), d['src'])
    if LAY not in ('LAY_n3d8s184', 'LAY_n3d6s184') or lab not in ('PM', 'MP'):
        stop('layout %s label %s' % (d['layout'], lab))
    if d.get('xbad'):
        stop('pairs open %s' % d['xbad'])
    if d.get('popen'):
        stop('fold pairs open %s' % str(d['popen'])[:300])
    PCS = d.get('pairc') or []
    OBL = [p for p in PCS if p.get('obl')]
    oblprep(d, OBL)
    gone = {p[x] for p in PCS for x in ('a', 'b')}
    if 'whull' not in d:
        xihull(d)
    if d.get('wbad') and (not d.get('wold')) and all((len(c['leaves']) == 1 and [int(v) for v in c['leaves'][0]['cs'] + c['leaves'][0]['hs']] == [int(v) for v in list(d['box']['cs']) + list(d['box']['hs'])] for c in d['wclasses'])):
        wpoly(d)
    if d.get('wbad') and (not d.get('wq')) and (not d.get('wk')):
        import w_apart
        why = w_apart.wsepk(d, lib(d))
        if why:
            why = why + '; ' + (w_apart.wsep(d, lib(d)) or '')
        if not d.get('wbad'):
            why = None
        if why:
            stop('chart W pairs open %s; %s' % (d.get('wbad'), why))
    XP = [tuple(p) for p in d.get('xpairs') or []]
    if len(XP) != len(d['nosep']):
        stop('close pairs without key %s' % d['nosep'])
    CL, WC = (d['classes'], d['wclasses'])
    n = len(CL)
    VC = any((c['kind'] == 'V' for c in CL))
    BASE = not VC and (not PCS) and (len(CL) == 104) and (len(WC) == 4) and (os.environ.get('BASEMOD') != '0')
    if n != 104 or len(WC) != 4 or VC or PCS if BASE else n != 120 or WC or lab != 'PM' if VC else n < 116 or len(WC) != 4 or n + len(WC) < 120:
        stop('classes %d + %d%s' % (n, len(WC), ' (base module)' if BASE else ''))
    if VC:
        d['wold'] = 'none'
    tup = lambda e: tuple((tup(x) for x in e)) if isinstance(e, (list, tuple)) else int(e) if isinstance(e, str) and e.isdigit() else e
    o_ = lambda k: ('out', k)
    m1, m2 = (('mul', o_(5), o_(7)), ('mul', o_(6), o_(8)))
    KLP = [(m1, m2), (('mul', m1, ('conj', m1)), ('mul', m2, ('conj', m2)))]
    islow = lambda r: int(r['kind']) in (3, 4, 5, 6, 7) or any((a[0] == 'lt' and (tup(a[1]), tup(a[2])) in KLP for a in r.get('atoms') or []))
    KLN = {'L': 3, 'B': 4}
    KL = {i for i, c in enumerate(CL) if c['kind'] in KLN and (c['census'] in os.environ.get('FORCEKL', '').split() or any((islow(x['rec']) for x in c['leaves'])))}
    KL = {i for i, c in enumerate(CL) if c['kind'] in {CL[k]['kind'] for k in KL}}
    if KL and VC:
        stop('KlowV classes %s in a combined leaf: no table yet' % sorted((CL[i]['census'] for i in KL)))
    has21 = lambda e: isinstance(e, (list, tuple)) and (len(e) == 2 and e[0] == 'out' and (int(e[1]) in (21, 22)) or any((has21(x) for x in e)))
    KE_ = any((int(x['rec']['kind']) == 5 or has21(x['rec'].get('atoms') or []) for c in CL if c['kind'] == 'L' for x in c['leaves'])) or any((c['census'] in os.environ.get('FORCEKE', '').split() for c in CL if c['kind'] == 'L'))
    has23 = lambda e: isinstance(e, (list, tuple)) and (len(e) == 2 and e[0] == 'out' and (int(e[1]) in (23, 24, 25, 26, 27)) or any((has23(x) for x in e)))
    OBT = [x for p in PCS for x in (p.get('obl') or {}).get('tubes', [])]
    KH_ = any((int(x['rec']['kind']) in (6, 7) or has23(x['rec'].get('atoms') or []) for x in [x for c in CL if c['kind'] == 'L' for x in c['leaves']] + OBT)) or any((c['census'] in os.environ.get('FORCEKH', '').split() for c in CL if c['kind'] == 'L'))
    if KE_ or KH_:
        if VC:
            stop('KillE / KillH classes in a combined leaf: no table yet')
        KL |= {i for i, c in enumerate(CL) if c['kind'] == 'L'}
        KLN['L'] = 7 if KH_ else 5
    for i in KL:
        for x in CL[i]['leaves']:
            x['rec']['kind'] = KLN[CL[i]['kind']]
    KP0 = KLN['L'] if any((CL[i]['kind'] == 'L' for i in KL)) else 0
    for p in PCS:
        if int(p.get('kind', 0)) == 0:
            p['kind'] = KP0
        elif int(p['kind']) == 2 and any((CL[i]['kind'] == 'B' for i in KL)):
            p['kind'] = KLN['B']
        if p['kind'] in (2, 4) and p.get('boxes') and KL:
            stop('fold pair %s %s of chart B with pair boxes beside a new kind' % (CL[p['a']]['census'], CL[p['b']]['census']))
    if KP0:
        for x in OBT:
            x['rec']['kind'] = KP0
    if KL:
        print('KILLH, KILLE and KLOW charts' if KH_ else 'KILLE and KLOW charts' if KE_ else 'KLOW charts', sorted({CL[i]['kind'] for i in KL}), len(KL), 'classes', 'fold pairs %d with kind %d' % (len(PCS), KP0) if PCS else '')
        KX = 'KS' if KH_ else 'KE' if KE_ else 'KL'
    SG = [i for i in range(n) if i not in gone]
    ns_ = len(SG)
    XF = bool(XP) or bool(PCS) or BASE
    if not tag.startswith('b_') or not tag.endswith('_r' + rt):
        stop('tag ' + tag)
    LOWF = not BASE and (not VC) and ((int(d['box']['cs'][2]) + int(d['box']['hs'][2])) ** 3 * 256 <= 9 * (1 << 180)) and (os.environ.get('LOWNAME') != '0')
    MOD = lab + ('mfB' if LOWF else 'mrB') + tag[2:-len('_r' + rt)].replace('_', 'x') + 'r' + rt
    if not MOD.isalnum():
        stop('name ' + MOD)
    su = lab == 'PM'
    TM = ('NPGHOLES1.D3PTMTab%sNRV1' if deg == 8 else 'NPGHOLES1.Tab%sNRd6V1') % lab
    TABX = TM + ('.tabsu' if su else '.tab') + ('_n3d8' if deg == 8 else '')
    WL = 'wok' if deg == 8 else 'wok6'
    TAB = TABX + '.toLeafTabNBG' if su else TABX
    if PCS and (not su):
        TABX = 'MXNPG.SU.tabsuMP' + ('' if deg == 8 else '6')
        TAB = TABX + '.toLeafTabNBG'
        TM = 'MXNPG.CoreSUV1'
    if VC:
        TM = 'MRNBT.TabPMNRVC2V1'
        TABX = TM + '.tabsu_n3d%d' % deg
        TAB = TABX + '.toLeafTabNBG'
    if KL:
        su_ = su or bool(PCS)
        TM = ('NPGKS.TabV1' if KH_ else 'MXNPG.Tab%sV1' % KX) + ('\nimport MXNPG.CoreSUV1' if PCS and (not su) else '')
        TABX = '%s.Tab%s%s.tab%s_n3d%d' % ('NPGKS' if KH_ else 'MXNPG', lab, KX, 'su' if su_ else '', deg)
        TAB = TABX + '.toLeafTabNBG' if su_ else TABX
    KC, KM, KE = ('MRNBT.KTcPMNRVC2', 'MRNBT.KTcPMNRVC2V1', 'MRNBT.KTcPMNRVC2EqV1') if VC else ('NPGKS.KTc%sKS' % lab, 'NPGKS.KTcV1', 'NPGKS.KTcEqV1') if KL and KH_ else ('MXNPG.KTc%s%s' % (lab, KX), 'MXNPG.KTc%sV1' % KX, 'MXNPG.KTc%sEqV1' % KX) if KL else ('FPTMD.KTc%sNR' % lab, 'FPTMD.KTc%sNRV1' % lab, 'FPTMD.KTc%sNREqV1' % lab)
    WK, SYS, PR = ('NPGPMJL.PW2', 'NPGPM1.D3PTMNP.sysNPM', '1 (-1)') if su else ('NPGPMJL.MW2', 'NPGPM1.D3PTMNP.sysNMP', '(-1) 1')
    ns = 'NPGPML.D3PTMT.' + MOD
    plan = []
    nkw = os.environ.get('NKW_SRC') or root
    sd = lambda p: os.path.join(nkw if p.startswith('NKW2') else root, p)
    if os.path.exists(sd('lists/%s.mods' % MOD)):
        print('EMIT_KEEP', MOD)
        return
    for p in ('NPGPML', 'NKW2/KWT/' + MOD, 'NKW2/P', 'lists'):
        os.makedirs(sd(p), exist_ok=True)

    def w(stage, mod, text):
        f = sd(mod.replace('.', '/') + '.lean')
        os.makedirs(os.path.dirname(f), exist_ok=True)
        open(f + '.tmp', 'w').write(text)
        os.rename(f + '.tmp', f)
        plan.append((stage, mod))
    note = '%s, box centre %s, half widths %s (%s, maCross3)' % (tag, ' '.join(d['box']['c']), ' '.join(d['box']['h']), HEAD)
    CSl, HSl = (zl(d['box']['cs']), nlist(d['box']['hs']))
    s = 'import PTMCore1.RBCoreV2\nimport PTMCore1.LayV1\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n/-! # NPGPML.%sRecV1: box and u-tube of the start box %s -/\n\nnamespace %s\n\nopen PTM PTMCore1\n\n' % (MOD, note, ns)
    s += 'def CS : List Int := %s\ndef HS : List Nat := %s\n\ntheorem box_ok : boxB %s CS HS = true := by decide +kernel\n\n' % (CSl, HSl, LAY)
    s += '/-- the u-tube on the whole box, radius 2^-%s (it holds the u-discs of all class tubes) -/\nnoncomputable def RU : TubeC := %s\n\nend %s\n' % (d['u_k'], tubec(d['utubes'][str(d['u_k'])]['rec']), ns)
    w(0, 'NPGPML.%sRecV1' % MOD, s)
    TL = []

    def walk(i, T, lo, hi):
        if T[0] == 'L':
            TL.append((i, T[1], lo, hi))
            return
        _, a, m, l, r = T
        walk(i, l, lo, '(Function.update %s %d %s)' % (hi, a, il(m)))
        walk(i, r, '(Function.update %s %d %s)' % (lo, a, il(m)), hi)
    for i, c in enumerate(CL):
        if any((int(x['rec']['kind']) != (KLN[c['kind']] if i in KL else {'L': 0, 'X': 1, 'B': 2, 'V': 5}[c['kind']]) for x in c['leaves'])):
            stop('kind of class %s' % c['census'])
        if i in gone:
            continue
        walk(i, c['tree'], '(loA CS HS)', '(hiA CS HS)')
    for p in PCS:
        for i, use in ((p['a'], p['use'][0]), (p['b'], p['use'][1])):
            for j in use:
                x = CL[i]['leaves'][j]
                TL.append((i, j, '(loA %s %s)' % (zl(x['cs']), nlist(x['hs'])), '(hiA %s %s)' % (zl(x['cs']), nlist(x['hs']))))
    kind = [KLN[c['kind']] if i in KL else {'L': 0, 'X': 1, 'B': 2, 'V': 5}[c['kind']] for i, c in enumerate(CL)]

    def bx(x):
        whole = [int(v) for v in x['cs']] == [int(v) for v in d['box']['cs']] and [int(v) for v in x['hs']] == [int(v) for v in d['box']['hs']]
        return ('CS', 'HS') if whole else (zl(x['cs']), nlist(x['hs']))
    ch = [TL[a:a + nch] for a in range(0, len(TL), nch)]
    if len(ch) > 1 and len(ch[-1]) < nch // 4:
        last = ch.pop()
        ch[-1] = ch[-1] + last
    assert sorted((q[:2] for c in ch for q in c)) == sorted((q[:2] for q in TL))
    for c, qs in enumerate(ch):
        s = 'import NPGPML.%sRecV1\nimport %s\nimport FPTMD.ChunkV1\n\n%snamespace %s\n\nopen PTM PTMCore1\n\n' % (MOD, KM, HD, ns)
        for i, j, lo, hi in qs:
            x = CL[i]['leaves'][j]
            cs, hs = bx(x)
            s += '/-- class %s, tube %d -/\nnoncomputable def R%d_%d : TubeC := %s\n\n' % (CL[i]['census'], j, i, j, tubec(x['rec']))
            s += 'theorem t%d_%d : FPTMD.tubeBCV %s %s.KTc (pins %s %s %s) R%d_%d = true := by decide +kernel\n\n' % (i, j, LAY, KC, LAY, cs, hs, i, j)
        s += 'end %s\n\n' % ns + ''.join(('#print axioms %s.t%d_%d\n' % (ns, i, j) for i, j, _, _ in qs))
        w(1, 'NPGPML.%sCh%dV1' % (MOD, c), s)
    op = 'open PTM PTMCore1 SPSP1.D3PTM MRNB\n\n'
    u = d['uq']
    s = ''.join(('import NPGPML.%sCh%dV1\n' % (MOD, c) for c in range(len(ch)))) + 'import MXNPG.FastV1\nimport %s\n\n%snamespace %s\n\n%s' % (TM, HD, ns, op)
    s += '/-- largest distance of a class tube from the u-model, radius and model error included -/\ndef RW : Nat := %s\n\n/-- polynomial model of the u-centre -/\nnoncomputable def UQD : UQ := ⟨%s, %s, %s, %s⟩\n\n' % (nl(d['rW']), nlist(u['e']), zl(u['g']), qp(u['q']), nl(u['d']))
    HU = {i: d['hull'][i] for i in SG}
    for p in PCS:
        HU[p['a']], HU[p['b']] = (p['Ha'], p['Hb'])
    for i in range(n):
        if HU[i] is None:
            continue
        s += 'noncomputable def H%d : List (ℤ × ℤ × ℕ) := [%s]\n\n' % (i, ', '.join(('(%s, %s, %s)' % (il(h[0]), il(h[1]), nl(h[2])) for h in HU[i])))
    for i, j, lo, hi in TL:
        cs, hs = bx(CL[i]['leaves'][j])
        s += 'theorem s%d_%d : (MT.leaf %s %s R%d_%d).sideB (sideN %s (%s.specM %d) UQD CS HS RW %d H%d) %s %s = true := MXNPG.sideN_of_F (by decide +kernel)\n\n' % (i, j, cs, hs, i, j, LAY, TAB, kind[i], kind[i], i, lo, hi)
    XC = sorted({(c, k) for i, j, k in XP for c in (i, j)})
    for i, k in XC:
        for j, x in enumerate(CL[i]['leaves']):
            cs, hs = bx(x)
            h = x['ks'][k]
            s += 'theorem n%d_%d_%d : (MT.leaf %s %s R%d_%d).keyB %s %d (.leaf (%s, %s, %s)) = true := MXNPG.keyB_of_F (by decide +kernel)\n\n' % (i, k, j, cs, hs, i, j, LAY, k, il(h[0]), il(h[1]), nl(h[2]))
    for p in PCS:

        def usek(T, q):
            if T[0] == 'N':
                usek(T[3], q)
                usek(T[4], q)
            elif T[0] == 'R':

                def tl(U):
                    return tl(U[3]) + tl(U[4]) if U[0] == 'N' else [U[1]]
                q.update(((p['a'], T[1], j) for j in tl(T[2])))
                q.update(((p['b'], T[1], j) for j in tl(T[3])))
        q = set()
        usek(p['tree'], q)
        for i, k, j in sorted(q):
            x = CL[i]['leaves'][j]
            cs, hs = bx(x)
            h = x['ks'][k]
            s += 'theorem n%d_%d_%d : (MT.leaf %s %s R%d_%d).keyB %s %d (.leaf (%s, %s, %s)) = true := MXNPG.keyB_of_F (by decide +kernel)\n\n' % (i, k, j, cs, hs, i, j, LAY, k, il(h[0]), il(h[1]), nl(h[2]))
    s += 'end %s\n\n' % ns + ''.join(('#print axioms %s.s%d_%d\n' % (ns, i, j) for i, j, _, _ in TL))
    w(2, 'NPGPML.%sSdV1' % MOD, s)
    for pi, p in enumerate(PCS):
        if not p.get('obl'):
            continue
        O = p['obl']
        TB, KS_, LV = (O['tubes'], {}, [])

        def ol(T, K):
            if T[0] == 'N':
                ol(T[3], K)
                ol(T[4], K)
            elif T[0] == 'O':
                for j in T[1:3]:
                    KS_[j] = K
                LV.append((T[1], T[2], T[3]))
        for z in O['slabs']:
            ol(z['tree'], z['K'])
        assert sorted(KS_) == list(range(len(TB)))
        oc = [list(range(a, min(a + nch, len(TB)))) for a in range(0, len(TB), nch)]
        if len(oc) > 1 and len(oc[-1]) < nch // 4:
            last = oc.pop()
            oc[-1] = oc[-1] + last
        for c, qs in enumerate(oc):
            s = 'import %s\nimport FPTMD.ChunkV1\nimport PTMCore1.LayV1\nimport MXNPG.OblPinsV1\n\n%s/-! # NPGPML.%sOb%dCh%dV1: tubes of the pair %s %s on oblique boxes, start box %s -/\n\nnamespace %s\n\nopen PTM PTMCore1\n\n' % (KM, HD, MOD, pi, c, CL[p['a']]['census'], CL[p['b']]['census'], note, ns)
            for j in qs:
                x = TB[j]
                s += 'noncomputable def Ro%d_%d : TubeC := %s\n\n' % (pi, j, tubec(x['rec']))
                s += 'theorem to%d_%d : FPTMD.tubeBCV %s %s.KTc (MXNPG.OBP.pinsP %s %s %s %s %s %s) Ro%d_%d = true := by decide +kernel\n\n' % (pi, j, LAY, KC, LAY, zl(x['cs']), nlist(x['hs']), il(KS_[j][0]), il(KS_[j][1]), il(KS_[j][2]), pi, j)
            s += 'end %s\n\n' % ns + ''.join(('#print axioms %s.to%d_%d\n' % (ns, pi, j) for j in qs))
            w(1, 'NPGPML.%sOb%dCh%dV1' % (MOD, pi, c), s)
        s = 'import NPGPML.%sSdV1\n' % MOD + ''.join(('import NPGPML.%sOb%dCh%dV1\n' % (MOD, pi, c) for c in range(len(oc)))) + 'import MXNPG.OblLeafV3\nimport %s\n\n%s/-! # NPGPML.%sOb%dSdV1: hull, side checks and products of the oblique tubes of the pair %s %s, start box %s -/\n\nnamespace %s\n\n%s' % (TM, HD, MOD, pi, CL[p['a']]['census'], CL[p['b']]['census'], note, ns, op)
        for u, HO_ in enumerate(O['HOs']):
            s += '/-- hull of the keys of a group of oblique tubes of the pair -/\nnoncomputable def HO%d_%d : List (ℤ × ℤ × ℕ) := [%s]\n\n' % (pi, u, ', '.join(('(%s, %s, %s)' % (il(h[0]), il(h[1]), nl(h[2])) for h in HO_)))
        for j, x in enumerate(TB):
            s += 'theorem so%d_%d : MXNPG.OB.sideO %s (%s.specM %d) UQD %s %s %s RW %d HO%d_%d %s %s Ro%d_%d = true := by decide +kernel\n\n' % (pi, j, LAY, TAB, p.get('kind', 0), il(KS_[j][0]), il(KS_[j][1]), il(KS_[j][2]), p.get('kind', 0), pi, x.get('h', 0), zl(x['cs']), nlist(x['hs']), pi, j)
        for a_, b_, k in LV:
            s += 'theorem xo%d_%d : MRNB.P2.samePB %s %d Ro%d_%d Ro%d_%d = true := by decide +kernel\n\n' % (pi, a_, LAY, k, pi, a_, pi, b_)
        s += 'end %s\n\n' % ns + ''.join(('#print axioms %s.so%d_%d\n' % (ns, pi, j) for j in range(len(TB)))) + ''.join(('#print axioms %s.xo%d_%d\n' % (ns, pi, a_) for a_, _, _ in LV))
        w(3, 'NPGPML.%sOb%dSdV1' % (MOD, pi), s)
    pr = {(i, j): [k, 0, False] for i, j, k in d['pairs']}
    for i, j, kn, sg in d['quads']:
        pr[i, j][1] = kn
        pr[i, j][2] = bool(sg)
    for i, j, k in XP:
        pr[i, j] = [k, 99, False]
    if len(pr) != ns_ * (ns_ - 1) // 2:
        stop('pairs %d of %d' % (len(pr), ns_ * (ns_ - 1) // 2))
    s = ('import NPGPML.%sSdV1\nimport %s\n\n%s/-! # NPGPML.%sV1: the %d ' + ('single ' if int(HEAD[11:-3]) > 6 else '') + 'classes L, X, B of the start box %s; %d tubes, %d classes on their own boxes -/\n\nnamespace %s\n\n%s' ) % (MOD, KE, HD, MOD, ns_, note, len(TL), sum((len(c['leaves']) > 1 for c in CL)), ns, op)
    s += 'noncomputable def RS : List (List (ℕ × ℕ × Bool)) := [%s]\n\n' % ',\n  '.join(('[' + ', '.join(('(%d, %d, %s)' % (pr[i, j][0], pr[i, j][1], 'true' if pr[i, j][2] else 'false') for j in SG if j > i)) + ']' for i in SG))
    s += 'theorem lay_ok : LayOK %s := ⟨%s_ok, by decide, by decide⟩\n\n' % (LAY, LAY)
    s += 'theorem trT {ps : List CM} {r : TubeC} (h : FPTMD.tubeBCV %s %s.KTc ps r = true) : tubeBC %s %s.KT ps r = true := by\n  have h1 := FPTMD.tubeBC_of_V h\n  rw [%s.KTc_eq] at h1\n  exact h1\n\n' % (LAY, KC, LAY, TAB, KC)
    s += 'theorem tubeU_c : FPTMD.tubeBCV %s %s.KTc (pins %s CS HS) RU = true := by decide +kernel\n\n' % (LAY, KC, LAY)
    s += 'theorem hq_ok : nearB %s ((mkAll %s (decTube %s RU).cen).1.getD 0 zero) (UQD.mod %s CS HS) 0 UQD.d = true := MXNPG.hq_of_F (by decide +kernel)\n\n' % ((LAY,) * 4)
    s += 'theorem uok : UOK %s CS HS RU UQD := ⟨lay_ok, rfl, box_ok, rfl, trT tubeU_c, rfl, hq_ok⟩\n\n' % TAB

    def tree(i, T):
        if T[0] == 'L':
            cs, hs = bx(CL[i]['leaves'][T[1]])
            return '(.leaf %s %s R%d_%d)' % (cs, hs, i, T[1])
        return '(.node %d %s %s %s)' % (T[1], il(T[2]), tree(i, T[3]), tree(i, T[4]))

    def psb(i, T):
        return 's%d_%d' % (i, T[1]) if T[0] == 'L' else '(sideB_node %s %s)' % (psb(i, T[3]), psb(i, T[4]))

    def pal(i, T):
        return '(trT t%d_%d)' % (i, T[1]) if T[0] == 'L' else '⟨%s, %s⟩' % (pal(i, T[3]), pal(i, T[4]))
    for i, c in enumerate(CL):
        if i in gone:
            continue
        s += 'noncomputable def T%d : MT := %s\n\nnoncomputable def C%d : Cls := ⟨%d, H%d, T%d⟩\n\n' % (i, tree(i, c['tree']), i, kind[i], i, i)
        s += 'theorem k%d : ClsChk %s CS HS RW UQD C%d := ⟨by decide +kernel, %s, %s⟩\n\n' % (i, TAB, i, psb(i, c['tree']), pal(i, c['tree']))
    s += 'noncomputable def CL : List Cls := [%s]\n\ntheorem all_ok : AllC (ClsChk %s CS HS RW UQD) CL :=\n  ⟨%s, trivial⟩\n\n' % (', '.join(('C%d' % i for i in SG)), TAB, ', '.join(('k%d' % i for i in SG)))
    if XF:

        def ntree(i, k, T):
            if T[0] == 'L':
                h = CL[i]['leaves'][T[1]]['ks'][k]
                return '(.leaf (%s, %s, %s))' % (il(h[0]), il(h[1]), nl(h[2]))
            return '(.node %d %s %s %s)' % (T[1], il(T[2]), ntree(i, k, T[3]), ntree(i, k, T[4]))

        def pkb(i, k, T):
            return 'n%d_%d_%d' % (i, k, T[1]) if T[0] == 'L' else '(keyB_node %s %s)' % (pkb(i, k, T[3]), pkb(i, k, T[4]))
        s += '/-- close pairs of classes: apart in the named key tube by tube -/\ndef XS : List (ℕ × ℕ × ℕ) := [%s]\n\n' % ', '.join(('(%d, %d, %d)' % (SG.index(p[0]), SG.index(p[1]), p[2]) for p in XP))
        for i, k in XC:
            s += 'noncomputable def N%d_%d : NT := %s\n\ntheorem q%d_%d : C%d.T.keyB %s %d N%d_%d = true := %s\n\n' % (i, k, ntree(i, k, CL[i]['tree']), i, k, i, LAY, k, i, k, pkb(i, k, CL[i]['tree']))
        for p, (i, j, k) in enumerate(XP):
            s += 'theorem x%d_c : MRNB.P2.crossM %s %d C%d.T N%d_%d C%d.T N%d_%d (loA CS HS) (fun _ => false) (hiA CS HS) = true := by decide +kernel\n\n' % (p, LAY, k, i, i, k, j, j, k)
            s += 'theorem x%d : SepX %s CS HS C%d C%d %d := MRNB.P2.sepX_of_crossM lay_ok rfl rfl k%d k%d q%d_%d q%d_%d x%d_c\n\n' % (p, TAB, i, j, k, i, j, i, k, j, k, p)
        s += 'theorem xs_ok : SepXS %s CS HS CL XS :=\n  %s\n\n' % (TAB, '⟨%s, trivial⟩' % ', '.join(('fun _ _ => x%d' % p for p in range(len(XP)))) if XP else 'trivial')
        s += 'theorem pairs_ok : triG (pairXB %s.xdT XS) (mkL 0 CL) RS = true := by decide +kernel\n\n' % TAB
    else:
        s += 'theorem pairs_ok : triB (pairB %s.xdT) (CL.map (fun c => (c.k, c.H))) RS = true := by decide +kernel\n\n' % TAB
    s += 'theorem hr_ok : RW ≤ (decTube %s RU).rad.getD 0 0 := by decide +kernel\n\ntheorem hlen : CL.length = %d := by decide +kernel\n\n' % (LAY, ns_)
    s += '/-- **the regular family of the start box** (%d classes, each on its own boxes) -/\nnoncomputable def reg := %s %s uok hr_ok CL all_ok %sRS pairs_ok\n\nend %s\n\n' % (ns_, 'famNBX' if XF else 'famNB', TAB, 'XS xs_ok ' if XF else '', ns)
    s += ''.join(('#print axioms %s.%s\n' % (ns, x) for x in ('uok', 'all_ok', 'pairs_ok', 'hr_ok', 'hlen', 'reg')))
    w(3, 'NPGPML.%sV1' % MOD, s)
    if VC:
        wn = 'NKW2.KWT.%s.R%s' % (MOD, rt)
        nw = nwt = 0
        s = 'import NPGPML.%sRecV1\nimport MRNBT.TabPMNRVC2V1\nimport MXNPG.WZeroV1\n\n%s/-! # %sV1: no chart W classes in the start box %s (its chart X classes are of kind XKO2): the empty family -/\n\nnamespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM MXNPG.WT %s\n\n' % (MOD, HD, wn, note, wn, ns)
        s += 'noncomputable def T : MinkVT1H1.W.SplitM.TubesWM2 (HK2.NearG.projNG %s) (InBoxNBG %s CS HS)\n    (memUX %s.nb (fun P => SPSP1.D3PTM.cenAt CS HS (cenOf %s (decTube %s RU).cen) P 0) (fun _ => radAt (decTube %s RU).rad 0)) := famW0 _ _ _\n\n' % (PR, SYS, SYS, LAY, LAY, LAY)
        s += 'theorem T_K : T.K = 0 := rfl\n\nnoncomputable def wW : ℤ := 0\n\ntheorem hW5 : ∀ P, InBoxNBG %s CS HS P → ∀ (j : Fin T.K) (z : ℕ → ℂ), T.memT P j z → ‖z 2‖ ≤ ((wW : ℤ) : ℝ) / 2 ^ 60 := famW0_key5 _ _ _ _\n\nend %s\n\n' % (SYS, wn)
        s += ''.join(('#print axioms %s.%s\n' % (wn, x) for x in ('T', 'T_K', 'hW5')))
        w(1, 'NKW2.KWT.%s.R%sV1' % (MOD, rt), s)
    elif d.get('wold'):
        wn = 'NKW2.KWT.%s.R%s' % (MOD, rt)
        nw = len(WC)
        WX = [c['leaves'][0] for c in WC]
        prs = [tuple(p) for p in d['wold']]
        nwt = nw
        CS, HS, RU, BOX = (ns + '.CS', ns + '.HS', ns + '.RU', ns + '.box_ok')
        L = 'PTMCore1.' + LAY
        PS = '(PTMCore1.pins %s %s %s)' % (L, CS, HS)
        TW = '%s.tubesWOfBQU_n3d%d' % (WK, deg)
        s = 'import NPGPML.%sRecV1\nimport %sCertPV1\n%simport FPTMD.ChunkSoundV1\n\n%s/-! # %sV1: the four chart W classes of the start box %s, on the whole box (pairs apart by key polynomials) -/\n\nnamespace %s\n\nopen PTM PTMCore1\n\n' % (MOD, WK, 'import NPGLAY.%sd6V1\n' % WK.split('.')[1] if deg == 6 else '', HD, wn, note, wn)
        for k, x in enumerate(WX):
            s += '/-- class %s -/\nnoncomputable def RW%d : PTMCore1.TubeC := %s\n\n' % (WC[k]['census'], k, tubec(x['rec']))
        s += 'noncomputable def RW : List PTMCore1.TubeC := [%s]\n\n' % ', '.join(('RW%d' % k for k in range(nw)))
        for k in range(nw):
            s += 'theorem t%d : PTMCore1.chunkBC %s %s.KT2 %s RW %d 1 = true := FPTMD.chunkBC_of_V (by decide +kernel)\n\n' % (k, L, WK, PS, k)
        s += 'theorem c1 : PTMCore1.chunkBC %s %s.KT2 %s RW 0 1 = true := t0\n\n' % (L, WK, PS)
        for k in range(1, nw):
            s += 'theorem c%d : PTMCore1.chunkBC %s %s.KT2 %s RW 0 %d = true :=\n  @PTMCore1.chunkBC_cat %s %s.KT2 %s RW %d 0 1 c%d t%d\n\n' % (k + 1, L, WK, PS, k + 1, L, WK, PS, k, k, k)
        s += 'theorem hlen : RW.length = %d := by decide +kernel\n\ntheorem chunk_all : PTMCore1.chunkBC %s %s.KT2 %s RW 0 RW.length = true := by\n  rw [hlen]\n  exact c%d\n\n' % (nw, L, WK, PS, nw)
        s += 'theorem side_ok : NPGPMJL.WS2.wSideB2 %s %s RW %s = true := by decide +kernel\n\ndef prs : List (ℕ × ℕ × ℕ) := [%s]\n\n' % (L, PS, RU, ', '.join(('(%d, %d, %d)' % p for p in prs)))
        s += 'theorem hprs : MinkVT1H1.WCP.pairsOKB RW.length prs = true := by decide +kernel\n\ntheorem sep_ok : PTMCore1.sepB %s (PTMCore1.keysOfC %s RW) prs = true := by decide +kernel\n\n' % (L, L)
        s += 'theorem k5_ok : MinkVT1H1.WC.key5B %s RW = true := by decide +kernel\n\ntheorem hcs : %s.length = 3 := by decide +kernel\n\n' % (L, CS)
        s += 'noncomputable def T : MinkVT1H1.W.SplitM.TubesWM2 (HK2.NearG.projNG %s)\n    (SPSP1.D3PTM.InBoxNBG %s %s %s)\n    (SPSP1.D3PTM.memUX %s.nb\n      (fun P => SPSP1.D3PTM.cenAt %s %s (PTMCore1.cenOf %s (PTMCore1.decTube %s %s).cen) P 0)\n      (fun _ => SPSP1.D3PTM.radAt (PTMCore1.decTube %s %s).rad 0)) :=\n  %s %s hcs RW %s _ _ rfl rfl chunk_all side_ok prs hprs sep_ok\n\n' % (PR, SYS, CS, HS, SYS, CS, HS, L, L, RU, L, RU, TW, BOX, RU)
        s += 'theorem T_K : T.K = %d := by\n  rw [show T.K = RW.length from rfl, hlen]\n\nnoncomputable def wW : ℤ := (MinkVT1H1.WC.wKey5 %s RW : ℤ)\n\n' % (nw, L)
        s += 'theorem hW5 : ∀ P, SPSP1.D3PTM.InBoxNBG %s %s %s P → ∀ (j : Fin T.K) (z : ℕ → ℂ), T.memT P j z →\n    ‖z 2‖ ≤ (wW : ℝ) / 2 ^ 60 :=\n  %s_key5 %s hcs RW %s _ _ rfl rfl chunk_all side_ok prs hprs sep_ok k5_ok\n\nend %s\n\n' % (SYS, CS, HS, TW, BOX, RU, wn)
        s += ''.join(('#print axioms %s.%s\n' % (wn, x) for x in ('chunk_all', 'side_ok', 'hprs', 'sep_ok', 'k5_ok', 'T', 'T_K', 'hW5')))
        w(1, 'NKW2.KWT.%s.R%sV1' % (MOD, rt), s)
    else:
        wn = 'NKW2.KWT.%s.R%s' % (MOD, rt)
        nw = len(WC)
        WH = d['whull']
        wW = max((abs(h[0]) + abs(h[1]) + h[2] for h in WH))
        mk_ = max((abs(h[0][0]) + abs(h[0][1]) + h[0][2] for h in [HU[i] for i in HU if HU[i] is not None] + [q['HX'] for q in (d.get('PBI') or {}).values()]))
        if mk_ * wW >= 1 << 120 or d.get('wq') or d.get('wk'):
            import math
            d['wsq'] = True
            wW = max((math.isqrt(h[0] ** 2 + h[1] ** 2) + 1 + h[2] for h in WH))
        if mk_ * wW >= 1 << 120:
            stop('size test of chart W: %.3f' % (mk_ * wW / 2.0 ** 120))
        fin = lambda pre: 'fun i => match i with ' + ' '.join(('| %d => %s%d' % (k, pre, k) for k in range(nw)))
        s = 'import NPGPML.%sSdV1\nimport MXNPG.WLab%sV1\nimport FPTMD.ChunkSoundV1\n%s\n%s/-! # %sV1: the four chart W classes of the start box %s, each with its tree of tubes -/\n\nnamespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM MRNB MXNPG.WT %s\n\n' % (MOD, '' if deg == 8 else 'd6', 'import MXNPG.WTreeV3\n' if d.get('wk') else 'import MXNPG.WTreeV2\n' if d.get('wq') else '', HD, wn, note, wn, ns)
        SW = lambda i: '(sideW %s UQD CS HS ((decTube %s RU).rad.getD 0 0) c%d)' % (LAY, LAY, i)
        WQ = 'WOK (HK2.NearG.projNG %s) %s %s' % (PR, SYS, LAY)
        nwt = 0
        for i, c in enumerate(WC):
            s += '/-- hull of xi of class %s -/\nnoncomputable def c%d : ℤ × ℤ × ℕ := (%s, %s, %s)\n\n' % (c['census'], i, il(WH[i][0]), il(WH[i][1]), nl(WH[i][2]))

            def wwalk(T, lo, hi):
                if T[0] == 'L':
                    x = c['leaves'][T[1]]
                    cs, hs = bx(x)
                    q = '%d_%d' % (i, T[1])
                    if int(x['rec']['kind']) != 4:
                        stop('kind of class %s' % c['census'])
                    return ('noncomputable def RW%s : TubeC := %s\n\n' % (q, tubec(x['rec'])) + 'theorem t%s : FPTMD.tubeBCV %s %s.KT2 (pins %s %s %s) RW%s = true := by decide +kernel\n\n' % (q, LAY, WK, LAY, cs, hs, q) + 'theorem w%s : NPGPMJL.WS2.wSideB2 %s (pins %s %s %s) [RW%s] RW%s = true := by decide +kernel\n\n' % (q, LAY, LAY, cs, hs, q, q) + 'theorem k%s : %s %s %s RW%s := %s_%s (by decide +kernel) rfl (FPTMD.tubeBC_of_V t%s) w%s\n\n' % (q, WQ, cs, hs, q, WL, lab, q, q) + 'theorem s%s : (MT.leaf %s %s RW%s).sideB %s %s %s = true := MXNPG.sideW_of_F (by decide +kernel)\n\n' % (q, cs, hs, q, SW(i), lo, hi), 1)
                _, a, m, l, r = T
                u1 = wwalk(l, lo, '(Function.update %s %d %s)' % (hi, a, il(m)))
                u2 = wwalk(r, '(Function.update %s %d %s)' % (lo, a, il(m)), hi)
                return (u1[0] + u2[0], u1[1] + u2[1])

            def wtree(T):
                if T[0] == 'L':
                    cs, hs = bx(c['leaves'][T[1]])
                    return '(.leaf %s %s RW%d_%d)' % (cs, hs, i, T[1])
                return '(.node %d %s %s %s)' % (T[1], il(T[2]), wtree(T[3]), wtree(T[4]))

            def wsb(T):
                return 's%d_%d' % (i, T[1]) if T[0] == 'L' else '(sideB_node %s %s)' % (wsb(T[3]), wsb(T[4]))

            def wal(T):
                return 'k%d_%d' % (i, T[1]) if T[0] == 'L' else '⟨%s, %s⟩' % (wal(T[3]), wal(T[4]))
            t, m = wwalk(c['tree'], '(loA CS HS)', '(hiA CS HS)')
            s += t
            nwt += m
            s += 'noncomputable def T%d : MT := %s\n\ntheorem hs%d : T%d.sideB %s (loA CS HS) (hiA CS HS) = true := %s\n\ntheorem ha%d : T%d.All (fun cs hs r => %s cs hs r) := %s\n\n' % (i, wtree(c['tree']), i, i, SW(i), wsb(c['tree']), i, i, WQ, wal(c['tree']))
        s += 'noncomputable def c : Fin %d → ℤ × ℤ × ℕ := %s\n\nnoncomputable def TT : Fin %d → MT := %s\n\n' % (nw, fin('c'), nw, fin('T'))
        s += 'theorem hs_ok : ∀ i, (TT i).sideB (sideW %s UQD CS HS ((decTube %s RU).rad.getD 0 0) (c i)) (loA CS HS) (hiA CS HS) = true := %s\n\n' % (LAY, LAY, fin('hs'))
        s += 'theorem ha_ok : ∀ i, (TT i).All (fun cs hs r => %s cs hs r) := %s\n\n' % (WQ, fin('ha'))
        if d.get('wk'):
            dc_ = lambda h: '(%s, %s, %s)' % (il(h[0]), il(h[1]), nl(h[2]))
            for i, h in enumerate(d['wk']):
                s += '/-- discs of z 4, z 5, z 6 on all tubes of class %s -/\nnoncomputable def K%d : H3 := (%s, %s, %s)\n\n' % (WC[i]['census'], i, dc_(h[0]), dc_(h[1]), dc_(h[2]))
                for k, pr_ in ((4, '1'), (5, '2.1'), (6, '2.2')):
                    s += 'theorem g%d_%d : T%d.sideB (sideK %s %d K%d.%s) (loA CS HS) (hiA CS HS) = true := by decide +kernel\n\n' % (k, i, i, LAY, k, i, pr_)
            s += 'noncomputable def HK : Fin %d → H3 := %s\n\n' % (nw, fin('K'))
            for k, pr_ in ((4, '1'), (5, '2.1'), (6, '2.2')):
                s += 'theorem g%d : ∀ i, (TT i).sideB (sideK %s %d (HK i).%s) (loA CS HS) (hiA CS HS) = true := %s\n\n' % (k, LAY, k, pr_, fin('g%d_' % k))
            s += 'theorem hsep : ∀ i j : Fin %d, i ≠ j → sepW (HK i) (HK j) = true := by decide +kernel\n\n/-- bound of xi on all tubes -/\nnoncomputable def wW : ℤ := %s\n\n' % (nw, il(wW))
        elif d.get('wq'):
            bt = lambda T: '(.leaf %s %s)' % (zl(T[1]), nlist(T[2])) if T[0] == 'L' else '(.node %d %s %s %s)' % (T[1], il(T[2]), bt(T[3]), bt(T[4]))
            for i, u_ in enumerate(d['wq']):
                s += '/-- small polynomial for xi of class %s -/\nnoncomputable def q%d : UQ := ⟨%s, %s, %s, %s⟩\n\n/-- radius around it that holds xi of all tubes of the class -/\nnoncomputable def rq%d : Nat := %s\n\n' % (WC[i]['census'], i, nlist(u_['e']), zl(u_['g']), qp(u_['q']), nl(u_['d']), i, nl(d['wqR'][i]))
                s += 'theorem hq%d : T%d.sideB (sideQ %s q%d rq%d) (loA CS HS) (hiA CS HS) = true := by decide +kernel\n\n' % (i, i, LAY, i, i)
            s += 'noncomputable def Q : Fin %d → UQ := %s\n\nnoncomputable def RQ : Fin %d → Nat := %s\n\n' % (nw, fin('q'), nw, fin('rq'))
            s += 'theorem hq_ok : ∀ i, (TT i).sideB (sideQ %s (Q i) (RQ i)) (loA CS HS) (hiA CS HS) = true := %s\n\n' % (LAY, fin('hq'))
            for i, j, T in d['wqD']:
                s += 'noncomputable def D%d_%d : MXNPG.WT.BT := %s\n\ntheorem hd%d_%d : D%d_%d.farB %s q%d q%d rq%d rq%d (loA CS HS) (hiA CS HS) = true := by decide +kernel\n\n' % (i, j, bt(T), i, j, i, j, LAY, i, j, i, j)
            zz = '⟨0, by decide⟩'
            pr = [(i, j) for i, j, T in d['wqD']]
            s += 'noncomputable def DD : Fin %d → Fin %d → MXNPG.WT.BT := fun i j => match i, j with %s | _, _ => .leaf [] []\n\n' % (nw, nw, ' '.join(('| %d, %d => D%d_%d' % (i, j, i, j) for i, j in pr)))
            s += 'theorem hsep : ∀ i j : Fin %d, i < j → (DD i j).farB %s (Q i) (Q j) (RQ i) (RQ j) (loA CS HS) (hiA CS HS) = true := fun i j => match i, j with %s\n\n' % (nw, LAY, ' '.join(('| %d, %d => fun h => %s' % (i, j, 'hd%d_%d' % (i, j) if i < j else 'absurd h (by decide)') for i in range(nw) for j in range(nw))))
            s += '/-- bound of xi on all tubes -/\nnoncomputable def wW : ℤ := %s\n\n' % il(wW)
        else:
            s += 'theorem hsep : ∀ i j : Fin %d, i ≠ j → farB (c i) (c j) 1 = true := by decide +kernel\n\n/-- bound of xi on all tubes -/\nnoncomputable def wW : ℤ := %s\n\n' % (nw, il(wW))
        s += ('theorem hw : ∀ i, ((c i).2.2 : ℤ) ≤ wW ∧ (c i).1 ^ 2 + (c i).2.1 ^ 2 ≤ (wW - ((c i).2.2 : ℤ)) ^ 2 := by decide +kernel' if d.get('wsq') else 'theorem hw : ∀ i, |(c i).1| + |(c i).2.1| + ((c i).2.2 : ℤ) ≤ wW := by decide +kernel') + '\n\nend %s\n\n' % wn
        s += ''.join(('#print axioms %s.%s\n' % (wn, x) for x in ('hs_ok', 'ha_ok', 'hsep', 'hw')))
        w(3, 'NKW2.KWT.%s.R%sV1' % (MOD, rt), s)
    for p in PCS:
        p.setdefault('kind', 0)
    if PCS:
        prn = 'NKW2.KWT.%s.Pr' % MOD
        mods = sorted({b for p in PCS for b in p['boxes']})
        TS = TABX
        Z0 = '(%s.pk ⟨%d, by decide⟩)' % (TS, KP0)
        CTX = '%s rfl uok hr_ok CL all_ok XS xs_ok RS pairs_ok T hW5' % TS
        s = 'import NPGPML.%sV1\nimport %sV1\nimport MRNB.MultiResNBWV1\nimport MXNPG.PairTreeV2\n%s%s' % (MOD, wn, 'import MXNPG.WSizeV1\n' if d.get('wsq') else '', 'import MXNPG.OblLeafV3\n' + ''.join(('import NPGPML.%sOb%dSdV1\n' % (MOD, q) for q, p in enumerate(PCS) if p.get('obl'))) if OBL else '') + ''.join(('import %s\n' % d['PBI'][b]['module'] for b in mods))
        s += '\n%s/-! # %sV1: the chart W family and the fold pairs %s of the start box %s -/\n\nnamespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM MRNB E23PL MXNPG.PT MXNPG.PB MXNPG.PK %s\n\n' % (HD, prn, ', '.join(('%s %s' % (CL[p['a']]['census'], CL[p['b']]['census']) for p in PCS)), note, prn, ns)
        if d.get('wold'):
            s += 'noncomputable def T := %s.T\n\ntheorem T_K : T.K = %d := %s.T_K\n\n' % (wn, nw, wn)
            h5 = '%s.hW5' % wn
        else:
            ar = '(proj := HK2.NearG.projNG %s) uok %d %s.c %s.TT %s.hs_ok %s.ha_ok %s' % (PR, nw, wn, wn, wn, wn, '%s.HK %s.g4 %s.g5 %s.g6 %s.hsep' % ((wn,) * 5) if d.get('wk') else '%s.Q %s.RQ %s.hq_ok %s.DD %s.hsep' % ((wn,) * 5) if d.get('wq') else wn + '.hsep')
            h5 = '(MXNPG.WT.famW' + ('K' if d.get('wk') else 'Q' if d.get('wq') else '') + '_key5%s %s %s.wW %s.hw)' % ('s' if d.get('wsq') else '', ar, wn, wn)
            s += 'noncomputable def T := MXNPG.WT.famW%s %s\n\ntheorem T_K : T.K = %d := rfl\n\n' % ('K' if d.get('wk') else 'Q' if d.get('wq') else '', ar, nw)
        s += 'theorem hW5 : ∀ P, InBoxNBG %s CS HS P → ∀ (j : Fin T.K) (z : ℕ → ℂ), T.memT P j z → ‖z 2‖ ≤ ((%s.wW : ℤ) : ℝ) / 2 ^ 60 := %s\n\n' % (SYS, wn, h5)
        s += '/-- a class of weight 2 on a node of the start box -/\nabbrev GG (k : Fin (%s).nK) (HL : List (List (ℤ × ℤ × ℕ))) (lo hi : ℕ → ℤ) : Prop :=\n  ∃ D : ClassData (BB %s lo hi) %s.Rel (uD %s %s CS HS RU), GoodK (sglA %s uok hr_ok CL all_ok XS xs_ok RS pairs_ok) T (%s.pk k) HL D\n\n' % (TS, SYS, SYS, SYS, LAY, TS, TS)
        if OBL:
            s += '/-- a class of weight 2 on an oblique node -/\nabbrev GO (k : Fin (%s).nK) (HL : List (List (ℤ × ℤ × ℕ))) (C0 S1 S2 : ℤ) (lo hi : ℕ → ℤ) : Prop :=\n  ∃ D : ClassData (MXNPG.OB.OBB %s CS HS C0 S1 S2 lo hi) %s.Rel (uD %s %s CS HS RU), GoodK (sglA %s uok hr_ok CL all_ok XS xs_ok RS pairs_ok) T (%s.pk k) HL D\n\n' % (TS, SYS, SYS, SYS, LAY, TS, TS)
        s += 'theorem hwf : progWFb %s.n %s.PK.YP = true := by decide +kernel\n\n' % (LAY, Z0)
        hl_ = lambda H: '[%s]' % ', '.join(('(%s, %s, %s)' % (il(h[0]), il(h[1]), nl(h[2])) for h in H))
        rw_ = lambda R: '[%s]' % ', '.join(('(%d, %d, %s)' % (x[0], x[1], 'true' if x[2] else 'false') for x in R))
        HXn = {b: 'HX%d' % q for q, b in enumerate(mods)}
        for b in mods:
            q = HXn[b][2:]
            m = d['PBI'][b]['module'][:-2]
            s += '/-- keys of the ball of pair box %s over the start box -/\nnoncomputable def HX%s : List (ℤ × ℤ × ℕ) := %s\n\n' % (b, q, hl_(d['PBI'][b]['HX']))
            s += 'theorem kx%s : ballKeyB %s %s.PK.YP %s.PK.YO %s.box.c7 %s.box.r7 (pins %s CS HS) HX%s = true := by decide +kernel\n\n' % (q, LAY, Z0, Z0, m, m, LAY, q)
            s += 'theorem hx%s : ∀ P, InBoxNBG %s CS HS P → ∀ z, inBall %s.CK.n %s.box.c7 %s.box.r7 z → ∀ q < HX%s.length, ‖%s.keyF P z q - hC HX%s q‖ ≤ hR HX%s q :=\n  ball_keys2 %s uok (by decide) hwf rfl kx%s\n\n' % (q, SYS, Z0, m, m, q, Z0, q, q, TS, q)
            s += 'theorem nz%s : (nzS %s.box.c7 %s.box.r7 0 && nzS %s.box.c7 %s.box.r7 1) = true := by decide +kernel\n\ntheorem mx%s : magH %s.wW HX%s = true := by decide +kernel\n\n' % (q, m, m, m, m, q, wn, q)
        for pi, p in enumerate(PCS):
            a, b = (p['a'], p['b'])
            hs_ = [x for x in (a, b) if HU[x] is not None]
            names = (['HO%d_%d' % (pi, u) for u in range(len(p['obl']['HOs']))] if p.get('obl') else []) + ['H%d' % x for x in hs_] + [HXn[x] for x in p['boxes']]
            s += '/-- all key hulls of the pair %s %s -/\nnoncomputable abbrev HL%d : List (List (ℤ × ℤ × ℕ)) := [%s]\n\n' % (CL[a]['census'], CL[b]['census'], pi, ', '.join(names))
            mem = lambda x: '(List.Mem.tail _ ' * names.index(x) + '(List.Mem.head _)' + ')' * names.index(x)
            for x, r in ((a, 'a'), (b, 'b')):
                if HU[x] is not None:
                    s += 'theorem p%d%s : rowAll %s.xdT CL %d H%d (%s) = true := by decide +kernel\n\ntheorem m%d%s : magH %s.wW H%d = true := by decide +kernel\n\n' % (pi, r, TS, p['kind'], x, rw_(p['rules'][r]), pi, r, wn, x)
            if p.get('obl'):
                for u in range(len(p['obl']['HOs'])):
                    s += 'theorem p%do%d : rowAll %s.xdT CL %d HO%d_%d (%s) = true := by decide +kernel\n\ntheorem m%do%d : magH %s.wW HO%d_%d = true := by decide +kernel\n\n' % (pi, u, TS, p['kind'], pi, u, rw_(p['obl']['ruleO'][u]), pi, u, wn, pi, u)
            for x in p['boxes']:
                s += 'theorem p%dx%s : rowAll %s.xdT CL %d %s (%s) = true := by decide +kernel\n\n' % (pi, HXn[x][2:], TS, KP0, HXn[x], rw_(p['rules'][x]))
            cnt = [0]

            def tm(i, U):
                if U[0] == 'L':
                    cs, hs = bx(CL[i]['leaves'][U[1]])
                    return ('(.leaf %s %s R%d_%d)' % (cs, hs, i, U[1]), '(side_sub s%d_%d (by decide +kernel))' % (i, U[1]), '(trT t%d_%d)' % (i, U[1]))
                x, y = (tm(i, U[3]), tm(i, U[4]))
                return ('(.node %d %s %s %s)' % (U[1], il(U[2]), x[0], y[0]), '(sideB_node %s %s)' % (x[1], y[1]), '⟨%s, %s⟩' % (x[2], y[2]))

            def nk(i, k, U):
                if U[0] == 'L':
                    h = CL[i]['leaves'][U[1]]['ks'][k]
                    return ('(.leaf (%s, %s, %s))' % (il(h[0]), il(h[1]), nl(h[2])), 'n%d_%d_%d' % (i, k, U[1]))
                x, y = (nk(i, k, U[3]), nk(i, k, U[4]))
                return ('(.node %d %s %s %s)' % (U[1], il(U[2]), x[0], y[0]), '(keyB_node %s %s)' % (x[1], y[1]))

            def go(U, lo, hi):
                nonlocal s
                if U[0] == 'N':
                    _, ax, m, l, r = U
                    x = go(l, lo, '(Function.update %s %d %s)' % (hi, ax, il(m)))
                    y = go(r, '(Function.update %s %d %s)' % (lo, ax, il(m)), hi)
                    return '(good_nodeK %s %s)' % (x, y)
                nm = 'g%d_%d' % (pi, cnt[0])
                cnt[0] += 1
                if U[0] == 'R':
                    k = U[1]
                    A, B_ = (tm(a, U[2]), tm(b, U[3]))
                    NA, NB = (nk(a, k, U[2]), nk(b, k, U[3]))
                    s += 'theorem %s : GG ⟨%d, by decide⟩ HL%d %s %s :=\n  good_regK %s (fun _ hP => inBox_of_BB (by decide +kernel) uok.hcs hP) (ka := %d) (by decide) (Ha := H%d) (Hb := H%d) (Ta := %s) (Tb := %s)\n    %s %s\n    %s %s\n    p%da p%db (q := %d) (by decide +kernel) (Na := %s) (Nb := %s) %s %s (by decide +kernel) m%da m%db (by decide) (by decide) %s %s\n\n' % (nm, p['kind'], pi, lo, hi, CTX, p['kind'], a, b, A[0], B_[0], A[1], A[2], B_[1], B_[2], pi, pi, k, NA[0], NB[0], NA[1], NB[1], pi, pi, mem('H%d' % a), mem('H%d' % b))
                    return nm
                x = U[1]
                m = d['PBI'][x]['module'][:-2]
                q = HXn[x][2:]
                cl = [(int(u) + int(v)) // 2 for u, v in zip(U[2], U[3])]
                hh = [(int(v) - int(u)) // 2 for u, v in zip(U[2], U[3])]
                s += 'theorem %s : GG ⟨%d, by decide⟩ HL%d %s %s :=\n  good_boxK2 %s (by decide +kernel) (k := 0) (by decide) (cl := %s) (hl := %s) (by decide +kernel) %s.box %s.hqx (by decide +kernel) rfl nz%s hx%s p%dx%s mx%s (by decide) %s\n\n' % (nm, p['kind'], pi, lo, hi, CTX, zl(cl), nlist(hh), m, m, q, q, pi, q, q, mem(HXn[x]))
                return nm
            KP = '⟨%d, by decide⟩' % p['kind']

            def goO(z):
                nonlocal s
                CTE = CTX.replace(' rfl uok', ' uok').replace(' T hW5', ' T')
                Kz = ' '.join((il(v) for v in z['K']))
                q0 = cnt[0]
                cnt[0] += 1
                s += 'noncomputable def lo%d_%d : ℕ → ℤ := fun i => (%s : List ℤ).getD i 0\n\nnoncomputable def hi%d_%d : ℕ → ℤ := fun i => (%s : List ℤ).getD i 0\n\n' % (pi, q0, zl(z['rlo']), pi, q0, zl(z['rhi']))

                def g(U, lo, hi):
                    nonlocal s
                    if U[0] == 'N':
                        _, ax, m, l, r = U
                        x = g(l, lo, '(Function.update %s %d %s)' % (hi, ax, il(m)))
                        y = g(r, '(Function.update %s %d %s)' % (lo, ax, il(m)), hi)
                        return '(MXNPG.OB.good_nodeO %s %s)' % (x, y)
                    nm = 'o%d_%d' % (pi, cnt[0])
                    cnt[0] += 1
                    s += 'theorem %s : GO %s HL%d %s %s %s :=\n  ' % (nm, KP, pi, Kz, lo, hi)
                    if U[0] == 'E':
                        s += 'MXNPG.OB.good_emptyO %s (by decide) (by decide +kernel)\n\n' % CTE
                        return nm
                    if U[0] == 'O':
                        _, ia, ib, k = U[:4]
                        X = p['obl']['tubes'][ia]
                        ha, hb = (X.get('h', 0), p['obl']['tubes'][ib].get('h', 0))
                        s += 'MXNPG.OB.good_oblK %s (ka := %d) (by decide) (Ha := HO%d_%d) (Hb := HO%d_%d) (cs := %s) (hs := %s) (r1 := Ro%d_%d) (r2 := Ro%d_%d) (by decide +kernel)\n    so%d_%d (trT to%d_%d) so%d_%d (trT to%d_%d) p%do%d p%do%d (q := %d) (by decide +kernel) xo%d_%d m%do%d m%do%d (by decide) (by decide) %s %s\n\n' % (CTX, p['kind'], pi, ha, pi, hb, zl(X['cs']), nlist(X['hs']), pi, ia, pi, ib, pi, ia, pi, ia, pi, ib, pi, ib, pi, ha, pi, hb, k, pi, ia, pi, ha, pi, hb, mem('HO%d_%d' % (pi, ha)), mem('HO%d_%d' % (pi, hb)))
                        return nm
                    x = U[1]
                    m = d['PBI'][x]['module'][:-2]
                    q = HXn[x][2:]
                    cu, hu = (U[4], U[5])
                    s += 'MXNPG.OB.good_boxO %s (k := 0) (by decide) %s.box rfl rfl rfl %s.hqx (csu := %s) (hsu := %s) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl nz%s hx%s p%dx%s mx%s (by decide) %s\n\n' % (CTX, m, m, zl(cu), nlist(hu), q, q, pi, q, q, mem(HXn[x]))
                    return nm
                return '(MXNPG.OB.good_slabO %s (by decide) (by decide +kernel) (by decide +kernel) %s)' % (CTE, g(z['tree'], 'lo%d_%d' % (pi, q0), 'hi%d_%d' % (pi, q0)))

            def slabs(Z, lo, hi):
                nonlocal s
                if len(Z) == 1:
                    t = goO(Z[0])
                    nm = 'g%d_%d' % (pi, cnt[0])
                    cnt[0] += 1
                    s += 'theorem %s : GG %s HL%d %s %s :=\n  %s\n\n' % (nm, KP, pi, lo, hi, t)
                    return nm
                k = len(Z) // 2
                m = Z[k]['lo'][0]
                return '(good_nodeK %s %s)' % (slabs(Z[:k], lo, '(Function.update %s 0 %s)' % (hi, il(m))), slabs(Z[k:], '(Function.update %s 0 %s)' % (lo, il(m)), hi))
            root_ = slabs(p['obl']['slabs'], '(loA CS HS)', '(hiA CS HS)') if p.get('obl') else go(p['tree'], '(loA CS HS)', '(hiA CS HS)')
            s += '/-- **the pair %s %s over the whole start box** -/\ntheorem pair%d : GG %s HL%d (loA CS HS) (hiA CS HS) :=\n  %s\n\n' % (CL[a]['census'], CL[b]['census'], pi, KP, pi, root_)
        s += 'end %s\n\n' % prn + ''.join(('#print axioms %s.pair%d\n' % (prn, pi) for pi in range(len(PCS))))
        w(4, prn + 'V1', s.replace('(k := 0)', '(k := %d)' % KP0))
        KB = len(PCS)
        br = lambda f: 'fun b => match b with ' + ' '.join(('| %d => %s' % (k, f(k)) for k in range(KB)))
        core = 'D3ASM1.Core.LeadCoreSU 1' if su else 'CHTail.LC.LeadCoreS 1'
        pn = 'NKW2.P.D3PTMWP.%sV1' % MOD
        s = 'import %sV1\n\n%s/-! # NKW2.P.%sV1: the complete piece (%d single classes, %d fold pairs, %d classes of chart W) of the start box %s -/\n\nnamespace %s\n\nopen SPSP1.D3PTM MRNB MXNPG.PT MXNPG.PK %s %s\n\n' % (prn, HD, MOD, ns_, KB, nw, note, pn, ns, prn)
        s += 'theorem mag_ok : CL.all (fun c => MRNB.magH %s.wW c.H) = true := by decide +kernel\n\n' % wn
        s += 'theorem count116 : 116 ≤ CL.length + 2 * %d := by\n  rw [hlen]\n  all_goals decide\n\ntheorem count120 : 120 ≤ CL.length + 2 * %d + T.K := by\n  rw [hlen, T_K]\n  all_goals decide\n\n' % (KB, KB)
        s += 'noncomputable def HLs : Fin %d → List (List (ℤ × ℤ × ℕ)) := %s\n\n' % (KB, br(lambda k: 'HL%d' % k))
        s += 'noncomputable def KDs : Fin %d → Fin (%s).nK := %s\n\n' % (KB, TABX, br(lambda k: '⟨%d, by decide⟩' % PCS[k]['kind']))
        s += 'theorem hD : ∀ b, GG (KDs b) (HLs b) (loA CS HS) (hiA CS HS) := %s\n\n' % br(lambda k: 'pair%d' % k)
        s += "theorem hDD : ∀ b b' : Fin %d, b ≠ b' → farK %s.xdT (KDs b).1 (KDs b').1 (HLs b) (HLs b') = true := %s\n\n" % (KB, TABX, "fun b b' h => absurd (Subsingleton.elim b b') h" if KB == 1 else 'by decide +kernel')
        pc = 'pieceNBPsu3 %s rfl uok hr_ok CL all_ok XS xs_ok RS pairs_ok T hW5 mag_ok KDs HLs hD hDD count116 count120' % TABX
        s += 'noncomputable def piece : RGK1.D3G.PieceC (%s) :=\n  %s\n\nend %s\n\n' % (core, pc if su else 'MXNPG.SU.toS (%s)' % pc, pn) + ''.join(('#print axioms %s.%s\n' % (pn, x) for x in ('mag_ok', 'count116', 'count120', 'piece')))
        w(5, 'NKW2.P.%sV1' % MOD, s)
        f = sd('lists/%s.mods' % MOD)
        open(f + '.tmp', 'w').write(''.join(('%d\t%s\n' % p for p in sorted(plan, key=lambda p: p[0]))))
        os.rename(f + '.tmp', f)
        print('EMIT_OK %s classes %d + %d tubes %d own-box classes %d Ch modules %d W tubes %d close pairs %s fold pairs %s' % (MOD, ns_, nw, len(TL), sum((len(c['leaves']) > 1 for c in CL)), len(ch), nwt, XP, [(CL[p['a']]['census'], CL[p['b']]['census'], p['boxes']) for p in PCS]))
        return
    if BASE:
        pn = 'NPGPMB.D3PTMB.%s' % MOD
        X = ns + '.'
        s = ('import NPGPML.%sV1\nimport %sV1\nimport MRNB.MultiResNBXV1\n' + ('import MXNPG.WSizeV1\n' if d.get('wsq') else '') + '\n%s/-! # NPGPMB.%sV1: the chart W family (%d classes) beside the base family of %d classes of the start box %s; the 12 E2 classes are missing on purpose (low cell, partner leaf in the sigma chart), so there is no piece here -/\n\nnamespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM MRNB\n\n') % (MOD, wn, HD, MOD, nw, n, note, pn)
        if d.get('wold'):
            s += '/-- the chart W family of the start box -/\nnoncomputable def T := %s.T\n\ntheorem T_K : T.K = %d := %s.T_K\n\n' % (wn, nw, wn)
            h5 = '%s.hW5' % wn
        else:
            ar = '(proj := HK2.NearG.projNG %s) %suok %d %s.c %s.TT %s.hs_ok %s.ha_ok %s' % (PR, X, nw, wn, wn, wn, wn, '%s.HK %s.g4 %s.g5 %s.g6 %s.hsep' % ((wn,) * 5) if d.get('wk') else '%s.Q %s.RQ %s.hq_ok %s.DD %s.hsep' % ((wn,) * 5) if d.get('wq') else wn + '.hsep')
            h5 = '(MXNPG.WT.famW' + ('K' if d.get('wk') else 'Q' if d.get('wq') else '') + '_key5%s %s %s.wW %s.hw)' % ('s' if d.get('wsq') else '', ar, wn, wn)
            s += '/-- the chart W family of the start box -/\nnoncomputable def T := MXNPG.WT.famW%s %s\n\ntheorem T_K : T.K = %d := rfl\n\n' % ('K' if d.get('wk') else 'Q' if d.get('wq') else '', ar, nw)
        if HEAD != 'emit_mrnb_v11.py':
            s += '/-- the kind table of the base classes (the join needs it as tab1) -/\nnoncomputable abbrev tab1 := %s\n\n' % TABX
        s += '/-- bound of key 5 of the chart W tubes (scale 2^60) -/\nnoncomputable def wW : ℤ := %s.wW\n\n' % wn
        s += 'theorem hW5 : ∀ P, InBoxNBG %s %sCS %sHS P → ∀ (j : Fin T.K) (z : ℕ → ℂ), T.memT P j z → ‖z 2‖ ≤ ((wW : ℤ) : ℝ) / 2 ^ 60 := %s\n\n' % (SYS, X, X, h5)
        s += 'theorem mag_ok : %sCL.all (fun c => MRNB.magH wW c.H) = true := by decide +kernel\n\n' % X
        s += 'theorem count104 : 104 ≤ %sCL.length := by\n  rw [%shlen]\n\nend %s\n\n' % (X, X, pn) + ''.join(('#print axioms %s.%s\n' % (pn, x) for x in ('T', 'T_K', 'hW5', 'mag_ok', 'count104')))
        w(4, 'NPGPMB.%sV1' % MOD, s)
        f = sd('lists/%s.mods' % MOD)
        open(f + '.tmp', 'w').write(''.join(('%d\t%s\n' % p for p in sorted(plan, key=lambda p: p[0]))))
        os.rename(f + '.tmp', f)
        print('EMIT_OK %s BASE classes %d + %d tubes %d own-box classes %d Ch modules %d W tubes %d close pairs %s' % (MOD, n, nw, len(TL), sum((len(c['leaves']) > 1 for c in CL)), len(ch), nwt, XP))
        return
    pn = 'NKW2.P.D3PTMWP.%sV1' % MOD
    core = 'D3ASM1.Core.LeadCoreSU 1' if su else 'CHTail.LC.LeadCoreS 1'
    X = ns + '.'
    s = ('import NPGPML.%sV1\nimport %sV1\nimport MRNB.MultiResNBWV1\n' + ('import MRNB.MultiResNBPV2\n' if XP else '') + ('import MXNPG.WSizeV1\n' if d.get('wsq') else '') + '\n%s/-! # NKW2.P.%sV1: the complete piece (%d + %d classes) of the start box %s -/\n\nnamespace %s\n\n') % (MOD, wn, HD, MOD, n, nw, note, pn)
    if d.get('wold'):
        s += '/-- the chart W family of the start box -/\nnoncomputable def T := %s.T\n\ntheorem T_K : T.K = %d := %s.T_K\n\n' % (wn, nw, wn)
        h5 = '%s.hW5' % wn
    else:
        ar = '(proj := HK2.NearG.projNG %s) %suok %d %s.c %s.TT %s.hs_ok %s.ha_ok %s' % (PR, X, nw, wn, wn, wn, wn, '%s.HK %s.g4 %s.g5 %s.g6 %s.hsep' % ((wn,) * 5) if d.get('wk') else '%s.Q %s.RQ %s.hq_ok %s.DD %s.hsep' % ((wn,) * 5) if d.get('wq') else wn + '.hsep')
        h5 = '(MXNPG.WT.famW' + ('K' if d.get('wk') else 'Q' if d.get('wq') else '') + '_key5%s %s %s.wW %s.hw)' % ('s' if d.get('wsq') else '', ar, wn, wn)
        s += '/-- the chart W family of the start box -/\nnoncomputable def T := MXNPG.WT.famW%s %s\n\ntheorem T_K : T.K = %d := rfl\n\n' % ('K' if d.get('wk') else 'Q' if d.get('wq') else '', ar, nw)
    s += 'theorem mag_ok : %sCL.all (fun c => MRNB.magH %s.wW c.H) = true := by decide +kernel\n\n' % (X, wn)
    s += 'theorem count116 : 116 ≤ %sCL.length := by\n  rw [%shlen]\n  all_goals decide\n\ntheorem count120 : 120 ≤ %sCL.length + T.K := by\n  rw [%shlen, T_K]\n  all_goals decide\n\n' % (X, X, X, X)
    s += 'noncomputable def piece : RGK1.D3G.PieceC (%s) :=\n  MRNB.%s %s %suok %shr_ok %sCL %sall_ok %s%sRS %spairs_ok rfl\n    T %s.wW %s mag_ok count116 count120\n\nend %s\n\n' % (core, ('pieceNBXW' if XP else 'pieceNBW') + ('su' if su else ''), TABX, X, X, X, X, '%sXS %sxs_ok ' % (X, X) if XP else '', X, X, wn, h5, pn)
    s += ''.join(('#print axioms %s.%s\n' % (pn, x) for x in ('mag_ok', 'count116', 'count120', 'piece')))
    w(4, 'NKW2.P.%sV1' % MOD, s)
    f = sd('lists/%s.mods' % MOD)
    open(f + '.tmp', 'w').write(''.join(('%d\t%s\n' % p for p in sorted(plan, key=lambda p: p[0]))))
    os.rename(f + '.tmp', f)
    print('EMIT_OK %s classes %d + %d tubes %d own-box classes %d Ch modules %d W tubes %d close pairs %s' % (MOD, n, nw, len(TL), sum((len(c['leaves']) > 1 for c in CL)), len(ch), nwt, XP))
if __name__ == '__main__':
    main()
