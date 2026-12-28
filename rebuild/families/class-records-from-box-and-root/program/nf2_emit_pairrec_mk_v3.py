"""writes the Lean texts of one pair record"""
import hashlib
import json
import os
import subprocess
import sys

LAY = 'LAY_n3d8s184'
XD = 'SPSP1.D3PTML.D3PTMTabNV5.xdT'
HDR = 'set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'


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
    if t in ('imNe', 'reNeg', 'reNegS'):
        return '.%s %s' % (t, ke(a[1]))
    if t == 'ltQ':
        return '.ltQ %s %s %d %d %d' % (ke(a[1]), ke(a[2]), int(a[3]), int(a[4]), int(a[5]))
    raise ValueError('KA ' + repr(a))


def key(q):
    return '(%s, %s, (nat_lit %d), (nat_lit %d))' % (hexlit(q[0]), hexlit(q[1]), int(q[2]), int(q[3]))


def tubec(r):
    cen = '[' + ', '.join(pair(p) for p in r['cen']) + ']'
    rad = '[' + ', '.join(str(int(x)) for x in r['rad']) + ']'
    Y = '[' + ', '.join('[' + ', '.join(pair(p) for p in row) + ']' for row in (r.get('Y') or [])) + ']'
    seed = '[' + ', '.join(pair(p) for p in (r.get('seed') or [])) + ']'
    atoms = '[' + ', '.join(ka(a) for a in (r.get('atoms') or [])) + ']'
    keys = '[' + ', '.join(key(q) for q in (r.get('keys') or [])) + ']'
    return '⟨%d, %s, %s, %s, %s, %s, %s⟩' % (int(r['kind']), cen, rad, Y, seed, atoms, keys)


def ilit(c):
    return '(Int.ofNat (nat_lit %d))' % c if c >= 0 else '(Int.negSucc (nat_lit %d))' % (-c - 1)


def main():
    st, pj, out = sys.argv[1:4]
    dec = len(sys.argv) > 4 and sys.argv[4] == "D"
    SND, FN = ("FPTMD.ChunkSoundV1", "FPTMD.tubeBC_of_V") if dec else ("FPTM.EvalSoundV1", "FPTM.tubeBC_of_U")
    raw = subprocess.run(['zstd', '-dcq', pj], stdout=subprocess.PIPE, check=True).stdout if pj.endswith('.zst') else open(pj, 'rb').read()
    d = json.loads(raw)
    sha = os.environ.get('RECORD_SUM') or hashlib.sha256(raw).hexdigest()[:16]
    if d.get('layout') != LAY or len(d['pairs']) != 2 or int(d['utube']['kind']) != 10:
        sys.exit('unexpected record form')
    for k, p in enumerate(d['pairs']):
        if not (p['info'].get('defl_tubeB') and p['info'].get('hull_ok')) or not d['summary']['u_ok']:
            sys.exit('record not complete: pair %d' % k)
        if int(p['deflated']['kind']) != 11 or int(p['hull']['kind']) != 0:
            sys.exit('pair %d kinds' % k)
    cs, hs = [int(x) for x in d['box']['cs']], [int(x) for x in d['box']['hs']]
    ns = 'NFV.' + st
    if 'member kill cover' not in d.get('record_kind', ''):
        sys.exit('not a member kill record')
    v = int(d['summary']['pair_var'])
    KT, CO, PM = {2: ('KT_P', 'containC', 'NFOLD2.PairFamG2V1'), 4: ('NFOLD2.KT_P4', 'NFOLD2.containC4', 'NFOLD2.PairFamG4V1')}[v]
    OP = 'namespace %s\n\nopen PTM PTMCore1 SPSP1.D3PTM\n\n' % ns
    PS = '(pins %s CS HS)' % LAY
    od = os.path.join(out, 'NFV')
    os.makedirs(od, exist_ok=True)

    def wr(nm, text):
        with open(os.path.join(od, st + nm + '.lean'), 'x') as f:
            f.write(text)

    s = 'import SPSP1.D3PTMPairUV1\nimport NFOLD2.PairCovV1\nimport NatLit\n\n' + HDR
    s += '/-! # NFV.%sRecV1 (nearFold2, nf2_emit_pairrec_mk_v3.py): data of one pair record, member kill, variable %d (sha16 %s) -/\n\n' % (st, v, sha) + OP
    s += 'noncomputable def CS : List ℤ := [%s]\n\n' % ', '.join(ilit(c) for c in cs)
    s += 'noncomputable def HS : List ℕ := [%s]\n\n' % ', '.join(str(h) for h in hs)
    s += 'noncomputable def RU : TubeC := %s\n\n' % tubec(d['utube'])
    for k, p in enumerate(d['pairs']):
        s += 'noncomputable def DR%d : TubeC := %s\n\n' % (k, tubec(p['deflated']))
        s += 'noncomputable def H%d : TubeC := %s\n\n' % (k, tubec(p['hull']))
        s += 'noncomputable def AT%d : List NFOLD2.KCell := [%s]\n\n' % (k, ',\n  '.join('(%s, %s, (nat_lit %d), [%s])' % (ilit(int(c[0])), ilit(int(c[1])), int(c[2]), ', '.join(ka(a) for a in c[3])) for c in p['info']['mem_cells']))
    s += 'theorem box_ok : boxB %s CS HS = true := by decide +kernel\n\ntheorem hcs : CS.length = 3 := by decide +kernel\n\nend %s\n' % (LAY, ns)
    wr('RecV1', s)
    for k in range(2):
        s = 'import NFV.%sRecV1\nimport %s\nimport %s\n\n' % (st, 'NFOLD2.PairRecC4V1' if v == 4 else 'SPSP1.D3PTMPairRecV1', SND) + HDR + OP
        s += 'theorem dr%d_ok : PTMCore1.tubeBC %s %s %s DR%d = true := %s (by decide +kernel)\n\nend %s\n\n#print axioms %s.dr%d_ok\n' % (
            k, LAY, KT, PS, k, FN, ns, ns, k)
        wr('P%daV1' % k, s)
    s = 'import NFV.%sP0aV1\nimport NFV.%sP1aV1\nimport %s\n\n' % (st, st, PM) + HDR + OP
    s += 'theorem ru_ok : PTMCore1.tubeBC %s KT_P %s RU = true := %s (by decide +kernel)\n\n' % (LAY, PS, FN)
    for k in range(2):
        s += 'theorem hull%d_ok : hullBC %s KT_P %s H%d = true := by decide +kernel\n\n' % (k, LAY, PS, k)
        s += 'theorem cont%d_ok : %s %s DR%d H%d %s = true := by decide +kernel\n\n' % (k, CO, LAY, k, k, PS)
        s += 'theorem mk%d_ok : NFOLD2.killG%d %s DR%d %s AT%d = true := by decide +kernel\n\n' % (k, v, LAY, k, PS, k)
        s += ('theorem pair%d_ok : NFOLD2.pairOKBg%d %s DR%d H%d RU AT%d = true := by\n  unfold NFOLD2.pairOKBg%d\n  rw [dr%d_ok, ru_ok, hull%d_ok, cont%d_ok, mk%d_ok]\n  decide +kernel\n\n') % (
            k, v, PS, k, k, k, v, k, k, k, k)
        s += 'theorem pairOK%d : NFOLD2.PairOKg%d CS HS DR%d H%d RU AT%d := NFOLD2.pairOKg%d_of_B box_ok pair%d_ok\n\n' % (k, v, k, k, k, v, k)
    s += 'theorem cross0_1 : NFOLD2.crossPPT H0 H1 = true := by decide +kernel\n\n'
    s += 'theorem cross1_0 : NFOLD2.crossPPT H1 H0 = true := by decide +kernel\n\nend %s\n\n' % ns
    for nm in ('pairOK0', 'pairOK1', 'cross0_1', 'cross1_0'):
        s += '#print axioms %s.%s\n' % (ns, nm)
    wr('V1', s)
    print('EMIT %s sha16 %s box %s %s' % (st, sha, d['summary']['box']['c'], d['summary']['box']['h']))


if __name__ == '__main__':
    main()
