"""one of the programs behind write_sides.py; README.md says what they do"""
import json, os, re, sys

AX = {'s': 0, 'c': 1, 'x': 2}
XF = [15, 16, 29, 30, 35, 21, 52, 49, 53, 55, 61, 65, 66, 67, 69, 75, 81]
NF = 82
RXCH = re.compile(r'^ChartSX(Mx2|Mix1|Mix3)FE([0-9pm]+)(?:E([0-9pm]+))?V1$')
CLS = {'Mx2': 'mix2', 'Mix1': 'mix1', 'Mix3': 'mix3'}
CANC = {'mix1': 'mix2', 'mix2': 'mix1', 'mix3': 'mix3'}
KITLEAF = os.environ.get('KITLEAF', 'K6')
D0 = int(os.environ.get('TRUNC', '6') or 6)
R4CHARTS = None if os.environ.get('R4CHARTS', 'ALL') == 'ALL' else set(os.environ['R4CHARTS'].split(','))

def toks(s):
    return [int(t.replace('m', '-')) for t in s.split('p')]

def code_of(test):
    if test.endswith('+F'):
        b_ = test[:-2]
        return 5 if b_ == 'KP' else 6 if b_ == 'L' else 7 if b_ == 'ZR' else None
    if test == 'sign':
        return 0
    if test == 'ZR':
        return 1
    if test == 'OUT':
        return 2
    if test == 'KP':
        return 3
    if test == 'L':
        return 4
    return None

def plan_pb(targets):

    A = {(1, 0): 0}
    PB = []

    def emit(op, val):
        reg = 9 + len(PB)
        PB.append(op)
        A.setdefault(val, reg)
        return reg

    def step(val, avail):
        for v, r in avail.items():
            if (-v[0], -v[1]) == val:
                return '.inv %d' % r
            if v[0] == val[0] and val[1] > v[1]:
                return '.two %d %d' % (r, val[1] - v[1])
        for v, r in avail.items():
            for w, r2 in avail.items():
                if (v[0] + w[0], v[1] + w[1]) == val:
                    return '.mul %d %d' % (r, r2)
        return None

    def cands(avail):
        out = set()
        vs = list(avail)
        for v in vs:
            out.add((-v[0], -v[1]))
            for w in vs:
                out.add((v[0] + w[0], v[1] + w[1]))
        return out

    emit('.one', (0, 0))
    emit('.mul 0 0', (2, 0))
    need = [t for t in dict.fromkeys(targets) if t not in ((4, 0), (-4, 0))]
    while len(PB) < 12:
        idx = 9 + len(PB)
        if idx == 15:
            emit(step((4, 0), A), (4, 0))
            continue
        if idx == 16:
            emit('.inv 15', (-4, 0))
            continue
        todo = [t for t in need if t not in A]
        if not todo:
            emit('.one', (0, 0))
            continue
        done = False
        for t in todo:
            op = step(t, A)
            if op:
                emit(op, t)
                done = True
                break
        if done:
            continue

        best = None
        for t in todo:
            for v in sorted(cands(A) | {(t[0], 0), (-t[0], 0), (-t[0], -t[1])}, key=lambda z: (abs(z[1]), abs(z[0]))):
                if v in A:
                    continue
                op = step(v, A)
                if not op:
                    continue
                B = dict(A)
                B[v] = -1
                if step(t, B):
                    best = (op, v)
                    break
            if best:
                break
        if not best:
            raise ValueError('power block: no way to %r from %r' % (todo, sorted(A)))
        emit(*best)
    full = dict(A)
    full.setdefault((4, 0), 15)
    full.setdefault((-4, 0), 16)
    miss = [t for t in targets if t not in full]
    if miss:
        raise ValueError('power block: missing %r (12 slots)' % miss)
    return PB, [full[t] for t in targets]

def lst(L):
    return '[' + ', '.join(str(v) for v in L) + ']'

def build_tree(leaves):
    out = []

    def go(pre, bx):
        if pre in leaves:
            out.append((leaves[pre], bx, pre))
            return '(.lf %d)' % leaves[pre], '(chkT_lf (by decide +kernel) L{sd}%d)' % (len(out) - 1)
        ext = {p[len(pre)] for p in leaves if p.startswith(pre) and len(p) > len(pre)}
        if len(ext) != 1:
            raise ValueError('tree not binary at %r: %r' % (pre, sorted(ext)))
        let = ext.pop()
        a = AX[let]
        c0, p0 = go(pre + let + '0', '(half %s %d false)' % (bx, a))
        c1, p1 = go(pre + let + '1', '(half %s %d true)' % (bx, a))
        return '(.nd %d %s %s)' % (a, c0, c1), '(chkT_nd (by decide +kernel) %s %s)' % (p0, p1)
    ct, pf = go('', 'rootB')
    return ct, pf, out

def read_trees(path):
    sides = {}
    for l in open(path):
        if l.startswith('#') or not l.strip():
            continue
        w = l.rstrip('\n').split('\t')
        tb, sd, ch, cl, pth, te = w[:6]
        sides.setdefault(tb, {}).setdefault(sd, dict(chart=ch, cls=cl, leaves=[]))['leaves'].append((pth if pth != '(root)' else '', te))
    return sides

def one(tb, sides, jsdir, outdir):
    J = json.load(open(os.path.join(jsdir, tb + '.json')))
    ch = J['chart']
    m = RXCH.match(ch)
    if not m:
        return dict(tube=tb, state='ERR', why='chart form %s' % ch)
    cl = CLS[m.group(1)]
    ex = toks(m.group(2))
    e2 = toks(m.group(3)) if m.group(3) else [0] * 6
    PB, e = plan_pb([(ex[j], e2[j]) for j in range(6)])
    face = re.match(r'^(C\d+F\d+[A-Z]*)T(\d+)$', tb)
    bund = 'SMT.%s.B%03d' % (face.group(1), int(face.group(2)) // 10)
    kit, kit0 = J['kit'], J['kit0']
    S8 = 'PK2.S8' + tb
    P0 = 'PK2.' + tb
    can = CANC[cl]

    bx6 = [int(v) for v in re.findall(r'[cg][012] := \((-?\d+)\)', J['T'])]
    assert len(bx6) == 6, 'box of T'
    c0_, h0_, c1_, h1_, c2_, h2_ = bx6
    r4 = R4CHARTS is None or ch in R4CHARTS
    L = ['import BBKF.MC.' + tb, 'import ' + bund, 'import LHF.FaceSideV1', 'import LHF.FaceSideV2', 'import BBK.JoinPV1', 'import JSL2h3bSX.TruncV1', 'import BBK.RowFactV1']
    if r4:
        L.append('import BBK.R4.' + ch)
    kinds = set()
    body, skipped, done = [], [], []
    heavy = []
    anyfl = False
    for sd in sorted(sides):
        S = sides[sd]
        lv = {}
        bad = None
        for pth, te in S['leaves']:
            k = code_of(te)
            if k is None or k > 7:
                bad = te
                break
            lv[pth] = k
        if bad:
            skipped.append((sd, bad))
            continue
        try:
            ct, pf, out = build_tree(lv)
        except ValueError as er:
            skipped.append((sd, str(er)[:80]))
            continue
        kinds |= {k for k, _, _ in out}
        sb = 'true' if sd == 'B' else 'false'
        fl = any(z[0] >= 5 for z in out)
        anyfl = anyfl or fl
        hv = fl or any(z[0] in (3, 4) for z in out)
        LF = ('FF1.leafHF K6 T pr .%s %s PB e' % (cl, sb)) if fl else ('LHF.leaf%s K6 T pr .%s %s PB e' % ('FH' if hv else 'FF', cl, sb))
        body += ['/-! ## side %s (sd = %s): %d parts (%s) -/' % (sd, sb, len(out), ', '.join('%d x code %d' % (sum(1 for z in out if z[0] == k), k) for k in sorted({z[0] for z in out}))),
                 'def tree%s : Ct := %s' % (sd, ct), 'theorem rf%s : LHF.rf%s .%s %s PB e = true := by decide +kernel' % (sd, 'FH' if hv else 'FF', cl, sb)]
        body += ['theorem L%s%d : %s %d %s = true := by decide +kernel   -- %s' % (sd, i, LF, k, bx, p or '(root)') for i, (k, bx, p) in enumerate(out)]
        body += ['theorem tree%s_ok : chkT (%s) tree%s rootB = true := %s' % (sd, LF, sd, pf.replace('{sd}', sd))]
        hvfix = (lambda t_: t_.replace('RLF1.LeafCloseDXrG 0 (', 'RLF1.LeafCloseDXrG (10 ^ 4) (', 1).replace('LHF.face_side .', 'LHF.face_sideH .', 1).replace('for every end mass', 'from the end mass 10^4 on', 1)) if hv else (lambda t_: t_)
        if fl:
            hvfix = (lambda t_: t_.replace('RLF1.LeafCloseDXrG 0 (', 'RLF1.LeafCloseDXrG (10 ^ 4) (', 1).replace('LHF.face_side .', 'FF1.face_sideF .', 1).replace('for every end mass', 'from the end mass 10^4 on (flipped pass)', 1))
        if r4:
            body += [hvfix('/-- **side %s of the face tube `%s` is closed for every end mass** -/' % (sd, tb)),
                     hvfix(('theorem side%s : RLF1.LeafCloseDXrG 0 (B3HT.zSideG (C1PD.canCls .%s) (B3HT.phi0 4 0) (B3HT.Ws EXp EXn E2p E2n) (fun σ _ x => 0 < σ ∧ 0 < x) %s %s.wd %s.ts6 %s.tsY\n'
                      '    (%d) (%d) (%d) (%d) (%d) (%d) %s.cenSt %s.radN PK2.%s.body PK2.%s.outB %s) (R0SE.NonOwn.clsIdx (C1PD.canCls .%s)) :=\n'
                      '  LHF.face_side .%s %s pb rf%s (by decide) (by decide) (by decide) (by decide)\n'
                      '    (fun σ a x y hb hσ hz => BBK.XQS.hrow_of_fact4 .%s EXp EXn E2p E2n %s %s_lok rfl %s.wd %s.ts6 %s.tsY (%d) (%d) (%d) (%d) (%d) (%d)\n'
                      '      PK2.%s.body PK2.%s.outB (by decide) (by decide) (by decide) BBK.R4.%s.row4 hb hσ hz)\n'
                      '    K6_lok rfl %s_lok rfl td ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩\n'
                      '    (fun s a x y hb hin hz => JSL2h3bSX.hyc_trunc %s_lok rfl td8 td tr _ y (SXC.JP.enc_joinP (c0 := (%d)) (h0 := (%d)) (c1 := (%d)) (h1 := (%d))\n'
                      '      (c2 := (%d)) (h2 := (%d)) (by decide) (by decide) (by decide) %s_lok rfl rfl rfl rfl %s.loc %s_lok rfl td8 rfl %s.loc data join s a x y hb hin hz))\n'
                      '    tree%s_ok') % (
                         sd, cl, kit0, P0, P0, P0, c0_, h0_, c1_, h1_, c2_, h2_, P0, P0, ch, ch, sb, cl, cl, sb, sd,
                         cl, kit0, kit0, P0, P0, P0, c0_, h0_, c1_, h1_, c2_, h2_, ch, ch, ch,
                         kit, kit, c0_, h0_, c1_, h1_, c2_, h2_, kit0, P0, kit, S8, sd)), '']
        else:
            body += ['-- side %s: no RowFact4 for the chart %s yet (hrow); the side line follows when it exists' % (sd, ch), '']
        if hv:
            heavy.append(sd)
        done.append(sd)
    if not done:
        return dict(tube=tb, state='NOSIDE', skipped=skipped)
    if anyfl:
        L.append('import FF1.FaceSideF1')
    L += [l for l in os.environ.get('FSIMPORT', '').split(';') if l]
    L += ['', 'set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', 'set_option profiler true',
          'set_option profiler.threshold 300', '',
          '/-! # BBKF.MS.%s (bandBeb1 gen_face_side_v1.py): the face tube `%s` (chart PK2.%s, class .%s, canonical .%s, finished tube %s in %s, '
          'certificate %s), sides %s. Standard axioms only. -/' % (tb, tb, ch, cl, can, P0, bund, S8, ' '.join(done)), '',
          'namespace BBKF.MS.%s' % tb, '', 'open SXC MixHoTM.V0 MixTM5 MixTMS MixTMKitsW192 PK2', '',
          J['T8'], 'def pr8 : List (ℕ × ℕ) := ' + J['pr8'], J['T'], 'def pr : List (ℕ × ℕ) := ' + J['pr'], '',
          'theorem td8 : tdOK %s T8 pr8 = true := by decide +kernel' % kit, 'theorem td : tdOK %s T pr = true := by decide +kernel' % kit,
          'theorem tr : JSL2h3bSX.truncOK T8 T %d = true := by decide +kernel' % D0,
          'theorem data : C1XL.Ext.dataB 6 %s.parSt %s.body %s.body = true := by decide +kernel' % (S8, 'PK2.' + ch, 'PK2.' + ch),
          'theorem join : joinOK T8 %s.radN %s %s.wd %s.ts6 %s.cenSt %s.rinN = true := by decide +kernel' % (S8, kit0, P0, P0, P0, P0), '',
          'def PB : List PI := [%s]' % ', '.join(PB), 'def e : List ℕ := ' + lst(e),
          'def EXp : List ℕ := ' + lst([max(v, 0) for v in ex]), 'def EXn : List ℕ := ' + lst([max(-v, 0) for v in ex]),
          'def E2p : List ℕ := ' + lst([max(v, 0) for v in e2]), 'def E2n : List ℕ := ' + lst([max(-v, 0) for v in e2]),
          'theorem pb : pbOK true PB e EXp EXn E2p E2n = true := by decide +kernel', '',
          'def xF : ℕ → ℕ\n' + '\n'.join('  | %d => %d' % (i, v) for i, v in enumerate(XF)) + '\n  | _ => 0', '',
          'theorem chkT_lf {f : ℕ → Bx → Bool} {k : ℕ} {b : Bx} (hp : posB b = true) (h : f k b = true) : chkT f (.lf k) b = true := by',
          '  simp only [chkT, hp, h, Bool.and_self]',
          'theorem chkT_nd {f : ℕ → Bx → Bool} {ax : ℕ} {l r : Ct} {b : Bx} (he : evn b ax = true) (hl : chkT f l (half b ax false) = true)',
          '    (hr : chkT f r (half b ax true) = true) : chkT f (.nd ax l r) b = true := by', '  simp only [chkT, he, hl, hr, Bool.and_self]', '']
    L += body + ['end BBKF.MS.%s' % tb, ''] + ['#print axioms BBKF.MS.%s.%s%s' % (tb, 'side' if r4 else 'tree', sd) + ('' if r4 else '_ok') for sd in done]
    os.makedirs(os.path.join(outdir, 'BBKF', 'MS'), exist_ok=True)
    open(os.path.join(outdir, 'BBKF', 'MS', tb + '.lean'), 'w').write('\n'.join(L) + '\n')
    return dict(tube=tb, state='OK', sides=done, heavy=heavy, r4=r4, skipped=skipped, kinds=sorted(kinds), PB=PB, e=e, cl=cl, can=can, bundle=bund,
                parts={sd: len(sides[sd]['leaves']) for sd in done})

if __name__ == '__main__':
    trees, jsdir, outdir = sys.argv[1:4]
    want = set(sys.argv[4:])
    S = read_trees(trees)
    for tb in S:
        if want and tb not in want:
            continue
        try:
            o = one(tb, S[tb], jsdir, outdir)
        except Exception as er:
            o = dict(tube=tb, state='ERR', why='%s %s' % (type(er).__name__, str(er)[:200]))
        print(json.dumps(o), flush=True)
