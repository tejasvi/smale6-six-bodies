import json
import os
import sys
KWTPFX = os.environ.get('KWTPFX', 'T2H1.PMW.KWT')
LAYJ = 'LAY_n3d4s184'
LAY = 'PTMCore1.LAY_n3d4s184'
def hexlit(h):
    h = h[2:] if h.startswith('0x') else h
    return '(nathex%% "%s")' % h
def pair(p):
    return '(%s, %s)' % (hexlit(p[0]), hexlit(p[1]))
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
    if t == 'imNe':
        return '.imNe %s' % ke(a[1])
    if t == 'reNeg':
        return '.reNeg %s' % ke(a[1])
    if t == 'reNegS':
        return '.reNegS %s' % ke(a[1])
    if t == 'ltQ':
        return '.ltQ %s %s %d %d %d' % (ke(a[1]), ke(a[2]), int(a[3]), int(a[4]), int(a[5]))
    raise ValueError('KA ' + repr(a))
def key(q):
    return '(%s, %s, (nat_lit %d), (nat_lit %d))' % (hexlit(q[0]), hexlit(q[1]), int(q[2]), int(q[3]))
def tubec(r):
    cen = '[' + ', '.join(pair(p) for p in r['cen']) + ']'
    rad = '[' + ', '.join(str(int(x)) for x in r['rad']) + ']'
    Y = '[' + ', '.join('[' + ', '.join(pair(p) for p in row) + ']' for row in r['Y']) + ']'
    seed = '[' + ', '.join(pair(p) for p in (r.get('seed') or [])) + ']'
    atoms = '[' + ', '.join(ka(a) for a in (r.get('atoms') or [])) + ']'
    keys = '[' + ', '.join(key(q) for q in (r.get('keys') or [])) + ']'
    return '⟨%d, %s, %s, %s, %s, %s, %s⟩' % (int(r['kind']), cen, rad, Y, seed, atoms, keys)
def cs_lit(cs):
    return '[%s]' % ', '.join('(Int.ofNat (nat_lit %d))' % c if c >= 0 else '(Int.negSucc (nat_lit %d))' % (-c - 1) for c in cs)
def hs_lit(hs):
    return '[%s]' % ', '.join('(nat_lit %d)' % h for h in hs)
def write_new(path, text):
    if os.path.exists(path):
        sys.exit('refusing to overwrite ' + path)
    with open(path, 'w') as f:
        f.write(text)
    print('WROTE', path, len(text))
def leaf_line(src, prefix):
    hits = [ln for ln in src.splitlines() if ln.startswith(prefix)]
    if len(hits) != 1:
        sys.exit('leaf source: %d lines start with %r' % (len(hits), prefix))
    return hits[0]
def main():
    a = sys.argv[1:]
    if len(a) not in (4, 7, 8):
        sys.exit(__doc__)
    js, root, stem, rootdir = a[:4]
    leafmod = a[4] if len(a) >= 7 else None
    leafwx = a[5] if len(a) >= 7 else None
    leafns = a[6] if len(a) >= 7 else None
    leafsrc = a[7] if len(a) == 8 else None
    d = json.load(open(js))
    if d['layout'] != LAYJ:
        sys.exit('layout %r is not %s' % (d['layout'], LAYJ))
    wk = [k for k in d.get('kinds', []) if k.get('name') == 'W']
    if len(wk) != 1 or int(wk[0]['index']) != 4:
        sys.exit('W kind entry %r is not one kind at index 4' % wk)
    kj_path = os.environ.get('W_KIND_JSON') or wk[0]['json']
    kj = json.load(open(kj_path))
    if kj.get('labels') != [1, -1]:
        sys.exit('W kind %s has labels %r, not PM [1, -1]' % (wk[0]['json'], kj.get('labels')))
    R = d['roots'][root]
    tubes = R['tubes']
    widx = [i for i, t in enumerate(tubes) if str(t['kind']) == 'W']
    if not widx:
        sys.exit('no W tubes in root %s' % root)
    for i in widx:
        if int(tubes[i]['rec']['kind']) != 4:
            sys.exit('W tube %d has record kind %r' % (i, tubes[i]['rec']['kind']))
    ww = [p for p in R['pairs'] if int(p[0]) in widx and int(p[1]) in widx]
    need = {(x, y) for x in widx for y in widx if x < y}
    have = {(min(int(p[0]), int(p[1])), max(int(p[0]), int(p[1]))) for p in ww}
    if need != have or any(int(p[2]) not in (5, 7, 8, 9) for p in ww):
        sys.exit('W-W pairs are not all present with a key in {5, 7, 8, 9}: %r' % ww)
    pos = {x: k for k, x in enumerate(widx)}
    prs = sorted((min(pos[int(p[0])], pos[int(p[1])]), max(pos[int(p[0])], pos[int(p[1])]), int(p[2])) for p in ww)
    n = len(widx)
    cs = [int(x) for x in d['box']['cs']]
    hs = [int(x) for x in d['box']['hs']]
    csl, hsl, rul = cs_lit(cs), hs_lit(hs), tubec(R['utube'])
    if leafsrc:
        src = open(leafsrc).read()
        want = {'def CS : List Int := ': csl, 'def HS : List Nat := ': hsl}
        for pre, body in want.items():
            ln = leaf_line(src, pre)
            if ln != pre + body:
                sys.exit('leaf %s line differs from this JSON' % pre.strip())
        ln = [x for x in src.splitlines() if x.startswith('noncomputable def RU : ')]
        if len(ln) != 1 or not ln[0].endswith(' := ' + rul):
            sys.exit('leaf RU line differs from this JSON')
        print('LEAF_LITERALS_MATCH', leafsrc)
    ns = '%s.%s.R%s' % (KWTPFX, stem, root)
    if leafmod:
        CSN, HSN, RUN, BOXN = leafns + '.CS', leafns + '.HS', leafns + '.RU', leafns + '.box_ok'
    else:
        CSN, HSN, RUN, BOXN = 'CS', 'HS', 'RU', 'box_ok'
    base = os.path.join(rootdir, stem)
    os.makedirs(base, exist_ok=True)
    s = 'import PTMCore1.RBCoreV2\nimport PTMCore1.LayV1\nimport NatLit\n'
    if leafmod:
        s += 'import %s\n' % leafmod
    s += '\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n'
    s += ('/-! # %s RecV1 (t2Hand1 py/pmw_emit_kwt_v2.py): the PM W block of far root %s of %s (sha-pinned by the caller):\n'
          '%s, the %d W records `RW0 .. RW%d` (record tube indices %s), `RW`. Literal formats as npgNearPM1\n'
          'emit_tab_leaf_lab_v1.py / mmNear1 emit_tab_leaf_v8k.py. -/\n\n') % (
        ns, root, os.path.basename(js),
        ('box / u-record = the leaf\'s `%s.CS` / `HS` / `RU` (%s)' % (leafns, leafmod)) if leafmod else 'box `CS` / `HS`, u-record `RU`',
        n, n - 1, widx)
    s += 'namespace %s\n\nopen PTM PTMCore1\n\n' % ns
    if not leafmod:
        s += 'def CS : List Int := %s\n' % csl
        s += 'def HS : List Nat := %s\n\n' % hsl
        s += 'theorem box_ok : PTMCore1.boxB %s CS HS = true := by decide +kernel\n\n' % LAY
        s += 'noncomputable def RU : PTMCore1.TubeC := %s\n\n' % rul
    for k, i in enumerate(widx):
        s += '/-- record tube %d (cls %s, %s) -/\nnoncomputable def RW%d : PTMCore1.TubeC := %s\n\n' % (
            i, tubes[i].get('cls'), tubes[i].get('kill_note'), k, tubec(tubes[i]['rec']))
    s += 'noncomputable def RW : List PTMCore1.TubeC := [%s]\n\n' % ', '.join('RW%d' % k for k in range(n))
    s += 'end %s\n' % ns
    write_new(os.path.join(base, 'R%sRecV1.lean' % root), s)
    PS = '(PTMCore1.pins %s %s %s)' % (LAY, CSN, HSN)
    s = ('import ' + KWTPFX + '.%s.R%sRecV1\nimport NPGPMJL.PW2KindV1\nimport FPTMD.ChunkSoundV1\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n'
         'set_option maxHeartbeats 0\n\n') % (stem, root)
    s += '/-! # %s ChV1: the PM W kind tube checks of the W records (one `decide +kernel` per record). -/\n\n' % ns
    s += 'namespace %s\n\nopen PTM PTMCore1\n\n' % ns
    for k in range(n):
        s += 'theorem t%d : PTMCore1.chunkBC %s NPGPMJL.PW2.KT2 %s RW %d 1 = true := FPTMD.chunkBC_of_V (by decide +kernel)\n\n' % (k, LAY, PS, k)
    s += 'end %s\n\n' % ns
    for k in range(n):
        s += '#print axioms %s.t%d\n' % (ns, k)
    write_new(os.path.join(base, 'R%sChV1.lean' % root), s)
    s = ('import ' + KWTPFX + '.%s.R%sChV1\nimport NPGPMJL.PW2CertPV1\nimport NPGLAY.PW2d4V1\n%s\nset_option autoImplicit false\nset_option maxRecDepth 100000\n'
         'set_option maxHeartbeats 0\n\n') % (stem, root, ('import %s\n' % leafwx) if leafwx else '')
    s += ('/-! # %s V1 (t2Hand1 py/pmw_emit_kwt_v2.py): the PM W family `T` (NPGPMJL.PW2.tubesWOfBP_n3d4) of far root %s of\n'
          '%s, `T_K : T.K = %d`, and its key-5 bound `hW5` with `wW := (wKey5 LAY RW : Z)` (NPGPMJL.PW2.tubesWOfBP_n3d4_key5): the `T`\n'
          'argument of MinkVT1H1.W.SplitMSU.pieceEscKNGsu 1 (-1) for this root (box `%s` / `%s`, u-record `%s`). -/\n\n') % (
        ns, root, os.path.basename(js), n, CSN, HSN, RUN)
    s += 'namespace %s\n\nopen PTM PTMCore1\n\n' % ns
    s += 'theorem c1 : PTMCore1.chunkBC %s NPGPMJL.PW2.KT2 %s RW 0 1 = true := t0\n\n' % (LAY, PS)
    for k in range(1, n):
        s += ('theorem c%d : PTMCore1.chunkBC %s NPGPMJL.PW2.KT2 %s RW 0 %d = true :=\n'
              '  @PTMCore1.chunkBC_cat %s NPGPMJL.PW2.KT2 %s RW %d 0 1 c%d t%d\n\n') % (k + 1, LAY, PS, k + 1, LAY, PS, k, k, k)
    s += 'theorem hlen : RW.length = %d := by decide +kernel\n\n' % n
    s += 'theorem chunk_all : PTMCore1.chunkBC %s NPGPMJL.PW2.KT2 %s RW 0 RW.length = true := by\n  rw [hlen]\n  exact c%d\n\n' % (
        LAY, PS, n)
    s += 'theorem side_ok : NPGPMJL.WS2.wSideB2 %s %s RW %s = true := by decide +kernel\n\n' % (LAY, PS, RUN)
    s += 'def prs : List (ℕ × ℕ × ℕ) := [%s]\n\n' % ', '.join('(%d, %d, %d)' % p for p in prs)
    s += 'theorem hprs : MinkVT1H1.WCP.pairsOKB RW.length prs = true := by decide +kernel\n\n'
    s += ('theorem sep_ok : PTMCore1.sepB %s (PTMCore1.keysOfC %s RW) prs = true := by decide +kernel\n\n'
          % (LAY, LAY))
    s += 'theorem k5_ok : MinkVT1H1.WC.key5B %s RW = true := by decide +kernel\n\n' % LAY
    s += 'theorem hcs : %s.length = 3 := by decide +kernel\n\n' % CSN
    if leafmod:
        CU, RU_ = leafns + '.boxD.cenU', leafns + '.boxD.radU'
        s += ('/-- **the PM W family of this root** (`T` of `pieceEscKNGsu 1 (-1)` on the leaf: `cs hs cu ru := %s %s %s %s`) -/\n'
              'noncomputable def T : MinkVT1H1.W.SplitM.TubesWM2 (HK2.NearG.projNG 1 (-1))\n'
              '    (SPSP1.D3PTM.InBoxNBG NPGPM1.D3PTMNP.sysNPM %s %s)\n'
              '    (SPSP1.D3PTM.memUX NPGPM1.D3PTMNP.sysNPM.nb (fun P => SPSP1.D3PTM.cenAt %s %s %s P 0)\n'
              '      (fun _ => SPSP1.D3PTM.radAt %s 0)) :=\n'
              '  NPGPMJL.PW2.tubesWOfBQU_n3d4 %s hcs RW %s %s %s rfl rfl chunk_all side_ok prs hprs sep_ok\n\n') % (
            CSN, HSN, CU, RU_, CSN, HSN, CSN, HSN, CU, RU_, BOXN, RUN, CU, RU_)
    else:
        s += ('/-- **the PM W family of this root** (`T` of `pieceEscKNGsu 1 (-1)`, with `cs := %s`, `hs := %s`, `rU := %s`) -/\n'
              'noncomputable def T : MinkVT1H1.W.SplitM.TubesWM2 (HK2.NearG.projNG 1 (-1))\n'
              '    (SPSP1.D3PTM.InBoxNBG NPGPM1.D3PTMNP.sysNPM %s %s)\n'
              '    (SPSP1.D3PTM.memUX NPGPM1.D3PTMNP.sysNPM.nb\n'
              '      (fun P => SPSP1.D3PTM.cenAt %s %s (PTMCore1.cenOf %s (PTMCore1.decTube %s %s).cen) P 0)\n'
              '      (fun _ => SPSP1.D3PTM.radAt (PTMCore1.decTube %s %s).rad 0)) :=\n'
              '  NPGPMJL.PW2.tubesWOfBQU_n3d4 %s hcs RW %s _ _ rfl rfl chunk_all side_ok prs hprs sep_ok\n\n') % (
            CSN, HSN, RUN, CSN, HSN, CSN, HSN, LAY, LAY, RUN, LAY, RUN, BOXN, RUN)
    s += 'theorem T_K : T.K = %d := by\n  rw [show T.K = RW.length from rfl, hlen]\n\n' % n
    s += '/-- the key-5 bound of this root: the max over the W records of `hiV` of the key-5 model -/\n'
    s += 'noncomputable def wW : ℤ := (MinkVT1H1.WC.wKey5 %s RW : ℤ)\n\n' % LAY
    s += ('/-- **the key-5 bound** (`hW5`) -/\n'
          'theorem hW5 : ∀ P, SPSP1.D3PTM.InBoxNBG NPGPM1.D3PTMNP.sysNPM %s %s P → ∀ (j : Fin T.K) (z : ℕ → ℂ), T.memT P j z →\n'
          '    ‖z 2‖ ≤ (wW : ℝ) / 2 ^ 60 :=\n'
          '  %s\n\n') % (CSN, HSN, ('NPGPMJL.PW2.tubesWOfBQU_n3d4_key5 %s hcs RW %s %s %s rfl rfl chunk_all side_ok prs hprs sep_ok k5_ok' % (
              BOXN, RUN, leafns + '.boxD.cenU', leafns + '.boxD.radU')) if leafmod else (
              'NPGPMJL.PW2.tubesWOfBQU_n3d4_key5 %s hcs RW %s _ _ rfl rfl chunk_all side_ok prs hprs sep_ok k5_ok' % (BOXN, RUN)))
    s += 'end %s\n\n' % ns
    for nm in ('chunk_all', 'side_ok', 'hprs', 'sep_ok', 'k5_ok', 'T', 'T_K', 'hW5'):
        s += '#print axioms %s.%s\n' % (ns, nm)
    write_new(os.path.join(base, 'R%sV1.lean' % root), s)
    print('EMITTED %s n=%d widx=%s prs=%s mode=%s' % (ns, n, widx, prs, ('leaf %s + %s' % (leafmod, leafwx)) if leafmod else 'own'))
main()
