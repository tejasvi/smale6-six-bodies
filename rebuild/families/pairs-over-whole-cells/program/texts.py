"""texts.py: the Lean texts of the pair certificates, byte for byte.

A region pair <s> has kernel modules GP3F.KG4.<s>.M<j> with 12 certificates each and one module GP3F.QRP.<s> that joins them over the region; many kernel modules are split into a
light one GP3F.KL4.<s>.M<j> (numbers and kernel checks over a small library) and a top (GP3F.KG4, the lemmas). A large group over a whole cell has kernel modules GP3F.KG3 or KG4 and one
module GP3F.QG5.<s>, cut into the parts A, F<k>, D, L<k>. The head comments stand in heads.json. They are those of the files of the proof, because Lean keeps them in the
compiled files; only the head of GP3F.QRP has a new wording (one line for one line)."""
import json, os, re
from fractions import Fraction
import rows, direct
from taylor import *
from members import member_data, cleaned, with_root, lo2, hi2

HEADS = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'heads.json')))
OPTIONS = ['set_option autoImplicit false', 'set_option linter.all false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '']
OPEN = 'open HA1.GK HA1.GK.TM2 C143L1 GBQ1E1C WDL1 WT1L HDP1 MixTM5 MixTMKits5 FLW494 L8B.F1.Iv'
NS = {'GZ': 'FGZ', 'MZ1': 'FMZ1', 'MZ2': 'FMZ2', 'HZ': 'FBZ0', 'NZ1': 'FBZ1', 'NZ2': 'FBZ2', 'MZ1S': 'FMZ1S', 'MZ2S': 'FMZ2S'}          # namespace HD45.<..> of a form
FILE = {'GZ': 'GZ', 'MZ1': 'MZ1', 'MZ2': 'MZ2', 'HZ': 'BZ0', 'NZ1': 'BZ1', 'NZ2': 'BZ2', 'MZ1S': 'MZ1S', 'MZ2S': 'MZ2S'}
BASE = lambda form: form[:3] if form.endswith('S') else form
KIT80 = 'HD45.MixKitS80W224V1'

lit = lambda v: str(v) if v >= 0 else '(%d)' % v
llist = lambda c: '[' + ', '.join(map(lit, c)) + ']'
box6 = lambda v: 'mkBoxW ' + ' '.join('(%d)' % x for x in v)
rect = lambda R: '⟨%s⟩' % ', '.join(map(lit, R))
hlit = lambda d: '(%s, %s, %d, %d, %d)' % (lit(d[0]), lit(d[1]), d[2], d[3], d[4])
qlit = lambda x: '((%d : ℚ) / %d)' % (Fraction(x).numerator, Fraction(x).denominator)
klit = lambda k: '(⟨%s, %s⟩ : HD45.FS5Q.QK)' % (lit(k[0]), ', '.join('(%s, %s)' % (lit(a), lit(b)) for a, b in k[1:]))
width = lambda cs: max(abs(x) for c in cs for x in c).bit_length() + 2
split = lambda form: form.endswith('S')
is_direct = lambda c: c['direct'] if 'direct' in c else 'k' in c['e']          # member data of the direct form

def packed(D, c, b):
    """one number with an offset digit of b bits for every monomial up to degree D"""
    o = 1 << (b - 1)
    return sum((x + o) << (b * i) for i, x in enumerate(list(c) + [0] * (nmon(D) - len(c))))

def literal(D, W, p):
    """a polynomial as the library's packed literal"""
    b = width(p)
    return '(ctN (pos %d %d %d %d) %d 0 (%d, %d))' % (W, D, *WEIGHTS[D], b, packed(D, p[0], b), packed(D, p[1], b))

# ---------------- one certificate ----------------
def member_text(KM, D, W, g, d, sp):
    """the lines of the polynomial member data: one or two members, root data"""
    zero = [[0] * nmon(D)] * 2; two = d['kind'] == 2; ph = d['ph'] if two else zero; out = []
    if two:
        p = cleaned(KM, ph); hph, hR0 = hull(KM, p), hull(KM, run(KM, g + [p], rows.ROOT)[3])
    else: hph = hR0 = (0, 0, KM.S, 0, 0)
    prog = rows.PAIRX if sp else rows.PAIR
    for s, M in zip((1, -1), d['mem']):
        cq = [cleaned(KM, q) for q in M['q']]; V = run(KM, g + [with_root(KM, ph if two else None, d['eh'], s)] + cq, prog); h = lambda i: hlit(hull(KM, V[i]))
        den, dev = ((33, (52, 54, 56)) if M['pm'] else (19, (25, 27, 29))) if sp else ((31, (48, 50, 52)) if M['pm'] else (18, (25, 27, 29)))
        out.append((M, '⟨%s, %s, %%s, %s⟩' % ('true' if M['pm'] else 'false', ', '.join([literal(D, W, q) for q in M['q']] + [str(x) for x in M['r']]),
                                             ', '.join([h(den)] + [h(i) for i in dev] + [hlit(hull(KM, z)) for z in cq] + [h(15), h(17)]))))
    return two, literal(D, W, ph), d['eh'], d['L'], hlit(hph), hlit(hR0), out

def certificate(c, G):
    """the lines of one certificate and its #print lines; G = the pair or group it belongs to"""
    i, form, sp, e, W = c['id'], c['form'], split(c['form']), c['e'], c['W']; gR, gM, cd, yd = c['cfg']; ns = 'HD45.' + NS[form]; sd = 'HD45.%s.sd5' % NS[BASE(form)]; nm = 'c%d' % i
    KM, g = environment(c); V = run(KM, g, rows.NZ[BASE(form)]); H = [hull(KM, g[j]) for j in (8, 9, 10, 11, 5, 3)] + [hull(KM, V[j]) for j in (26, 27, 28)]; form5 = 'k' in e
    check = '%s.checkFace%s' % (ns, form) + (('5qX' if sp else '5q') if form5 else ''); numbers = ' '.join(map(hlit, H))
    if form5:
        k = (int(e['k'][0]),) + tuple(tuple(int(v) for v in x) for x in e['k'][1:]); R = run(KM, g, rows.directX(k) if sp else rows.direct(k)); numbers += ' ' + klit(k) + ' ' + ' '.join(hlit(hull(KM, R[r])) for _, r in (rows.DIRECTX if sp else rows.DIRECT))
    bx, by = width([z for x in c['X'] for z in x]), width([z for y in c['Y'] for z in y]); num = lambda D, x, b: '(%d, %d)' % (packed(D, x[0], b), packed(D, x[1], b))
    o = ['-- certificate %s, box %s' % (nm, c['code'] or 'whole'), 'noncomputable def %s_pc : List Int := %s' % (nm, llist(c['pc'])), 'noncomputable def %s_h : List Int := %s' % (nm, llist(c['h'])),
         'noncomputable def %s_rR : List Nat := %s' % (nm, llist(c['rad'][:11])), 'noncomputable def %s_rI : List Nat := %s' % (nm, llist(c['rad'][11:])),
         'noncomputable def %s_Xn : List (Nat × Nat) := [%s]' % (nm, ',\n '.join(num(cd, x, bx) for x in c['X'])),
         'noncomputable def %s_X : List MixTM5.CT := %s_Xn.map (ctN (pos %d %d %d %d) %d %d)' % (nm, nm, W, cd, *WEIGHTS[cd], bx, c['SX']),
         'noncomputable def %s_Yn : List (List (Nat × Nat)) := [%s]' % (nm, ',\n '.join('[' + ', '.join(num(yd, y, by) for y in c['Y'][11 * r:11 * r + 11]) + ']' for r in range(11))),
         'noncomputable def %s_Y : List (List MixTM5.CT) := %s_Yn.map fun row => row.map (ctN (pos %d %d %d %d) %d %d)' % (nm, nm, W, yd, *WEIGHTS[yd], by, c['SY']),
         'theorem %s_ok : %s K%d K%d K%d K%d K%d_lok K%d_lok %s_pc %s_h %s_rR %s_rI %s_X %s_Y %s = true := by decide +kernel' % ((nm, check, gR, gM, cd, yd, gR, gM) + (nm,) * 6 + (numbers,)),
         'def b%d : LBox := %s' % (i, box6(c['box'][0::2] + c['box'][1::2]))]
    rects = lambda name, R: ['def %s : Fin 5 → CRect' % name] + ['  | %d => %s' % (x, rect(R[x])) for x in range(4)] + ['  | _ => %s' % rect(R[4])]
    fam = {'brStd': '', 'brS': 'S', 'brT3': 'T3'}[G['family']]; br = ('%d %d (by decide +kernel)' % (G['branch'], G['K'])) if G['family'] == 'brS' else '%d (by decide +kernel)' % G['branch']
    head = '%s.pairAtF%s_cert%%s K%d K%d K%d K%d K%d_lok K%d_lok rfl rfl %%s c%d_ok b%d (by decide +kernel) %s' % (ns, fam, gR, gM, cd, yd, gR, gM, i, i, br); pr = []
    if form5:
        o += rects('Rp%d' % i, e['Rp']) + rects('Rm%d' % i, e['Rm']); boxes = ['Rp%d' % i, 'Rm%d' % i]
        proof = head % ('5rX' if sp else '5q' if G.get('old') == 'KR2' else '5r', ' '.join('_' * (35 if sp else 34))) + ' %s %s %s Rp%d Rm%d (by decide +kernel) Rg' % (qlit(Fraction(*map(int, e['eps']))), *('true' if x else 'false' for x in (e['pmp'], e['pmm'])), i, i)
    else:
        two, ph, eh, L, hph, hR0, mem = member_text(KM, gM, W, g, e, sp)
        for (M, t), z in zip(mem, 'pm'): o += rects('R%s%d' % (z, i), M['R'])
        o += ['def m%s%d : HD45.FSC.MemC := %s' % (z, i, t % ('R%s%d' % (z, i))) for (_, t), z in zip(mem, 'pm')]
        o += ['def d%d : HD45.FSC.DatC := ⟨%s, %s, %d, %d, %s, %s, mp%d, %s%d⟩' % (i, 'true' if two else 'false', ph, eh, L, hph, hR0, i, 'mm' if two else 'mp', i),
              'theorem m%d_ok : HD45.%s K%d K%d_lok (MixTMS.envMof K%d K%d 11 %s_pc %s_h %s_rR %s_rI (MixTMS.xR K%d K%d %s_X)) %s d%d = true := by decide +kernel' % (i, 'FSCX.memCX' if sp else 'FSC.memC', gM, gM, gR, gM, nm, nm, nm, nm, gR, cd, nm, hlit(H[4]), i)]
        boxes = ['d%d.mp.R' % i, 'd%d.mm.R' % i]; proof = head % ('CX' if sp else 'C', ' '.join('_' * 15)) + ' d%d m%d_ok Rg' % (i, i); pr.append('m%d_ok' % i)
    left = '%s.PairAtF %d' % (ns, G['branch']) if G['family'] == 'brStd' else 'HD45.FBS.PairAtGB %d %s %d' % (G['cls'], branch_text(G), G['branch'])
    o += ['theorem l%d (Rg : ℝ → ℝ → ℝ → Prop) : %s [%s] b%d (%s.certSetF K%d K%d K%d c%d_pc c%d_h c%d_rR c%d_rI c%d_X b%d Rg) Rg :=' % ((i, left, ', '.join('%s %s' % (sd, x) for x in boxes), i, ns, gR, gM, cd) + (i,) * 6), '  ' + proof, '']
    if c['S'] == 80: o = [kit80(x) for x in o]
    return o, pr + ['l%d' % i]

kit80 = lambda s: re.sub(r'\bK(\d+)(_lok)?\b', r'HD45.MixKit80.K\1\2', s)
def branch_text(G): return '(WT1L.brS %d (fun _ _ _ => (1 / 2 ^ %d : ℝ)))' % (G['cls'], G['K']) if G['family'] == 'brS' else '(WT1L.brT3 4 1)' if G['family'] == 'brT3' else '(WT1L.brStd %d)' % G['cls']
def imports(cs, G):
    if G['family'] != 'brStd': return ['HD45.FaceSPair' + {'brS': 'BrS', 'brT3': 'BrT3'}[G['family']]]
    return sorted({'HD45.Face%sS5%s' % (FILE[c['form']], 'Q' if G.get('old') == 'KR2' else 'R' if is_direct(c) else 'C') for c in cs})

def kernel_module(name, cs, G):
    """GP3F.KG2 / KG3 / KG4 (groups), KR2 / KS2 / KC2 (one pair over a whole cell, older forms): some 12 certificates, whole (before a split into light module and top)"""
    old = G.get('old'); form = G.get('form'); which = {'KG2': 'kernel2', 'KR2': 'pair5', 'KS2': 'pair5', 'KC2': 'pairC'}.get(old, 'kernel')
    fam = {'brStd': 'brStd', 'brS': 'brS K = %s' % G['K'], 'brT3': 'brT3 4 1'}[G['family']]
    o = ['import FLW494.EncV2', 'import MixTMKitLok160V1', 'import WDL1.BoxW'] + (['import ' + KIT80] if any(c['S'] == 80 for c in cs) else []) + ['import ' + m for m in imports(cs, G)] + [''] + OPTIONS + [
        HEADS[which] % dict(G, named=G.get('other', {}).get(int(name.rsplit('.M', 1)[1]), G['named']), name=name, first=cs[0]['id'], last=cs[-1]['id'], fam=fam, N=G.get('N') or len(G['leaves']), total=len(G['certs']), ns=NS.get(form), member='mem5q v3' if old == 'KR2' else 'FaceSep5R mem5r'), '', 'namespace ' + name, '', OPEN, '']
    pr = []
    for c in cs:
        a, b = certificate(c, G); o += a; pr += b
    return '\n'.join(o + ['end ' + name, ''] + ['#print axioms %s.%s' % (name, x) for x in pr]) + '\n'

# ---------------- the module over all boxes ----------------
def cuts(idx, boxes, L, H):
    """the tree of halvings of the region [L, H] whose leaves are the boxes"""
    if len(idx) == 1: return '(.cert %d)' % idx[0]
    best = None
    for middle in (True, False):          # a cut in the middle wins, then the lowest axis
        for a in range(3):
            mid = (L[a] + H[a]) >> 1
            for m in ([mid] if middle else sorted({boxes[q][s][a] for q in idx for s in (0, 1)})):
                if not L[a] < m < H[a]: continue
                left = [q for q in idx if boxes[q][1][a] <= m]; right = [q for q in idx if boxes[q][0][a] >= m]
                if left and right and len(left) + len(right) == len(idx) and (best is None or (abs(m - mid), a) < best[0]): best = ((abs(m - mid), a), a, m, left, right)
        if best: break
    assert best, 'no cut'
    _, a, m, left, right = best; h1, l2 = list(H), list(L); h1[a] = l2[a] = m
    return '(.node %d %s %s %s)' % (a, lit(m), cuts(left, boxes, L, h1), cuts(right, boxes, l2, H))

def joining_module(G, chunk=256):
    """GP3F.QRP (a region pair) or GP3F.QG5 (a group over a whole cell): boxes, tree, sets and the statement on every box"""
    N, p, cls, b = len(G['leaves']), G['p'], G['cls'], G['branch']; cs = {c['id']: c for c in G['certs']}; region = 'region' in G; BR = branch_text(G); name = G['module']; std = G['family'] == 'brStd'; own = G['owner']
    boxes = [([l['box'][0], l['box'][2], l['box'][4]], [l['box'][1], l['box'][3], l['box'][5]]) for l in G['leaves']]; T0 = [min(x[0][a] for x in boxes) for a in range(3)], [max(x[1][a] for x in boxes) for a in range(3)]
    parts = [(j, min(j + chunk, N)) for j in range(0, N, chunk)]; CB = G.get('cellbox') or 'WDL1.F.CB.c%d' % G['cell']; five = is_direct
    def tree(lo, hi, leaf): m = (lo + hi) // 2; return leaf(lo) if hi - lo == 1 else '(cond (Nat.blt n %d) %s %s)' % (m, tree(lo, m, leaf), tree(m, hi, leaf))
    def over(c0, c1, leaf): m = (c0 + c1) // 2; return leaf(c0) if c1 - c0 == 1 else '(cond (Nat.blt n %d) %s %s)' % (parts[m][0], over(c0, m, leaf), over(m, c1, leaf))
    def gaps(i): c = cs[i]; return '[%s]' % ', '.join('HD45.%s.sd5 %s.%s' % (NS[BASE(c['form'])], own[i], x) for x in (['Rp%d' % i, 'Rm%d' % i] if five(c) else ['d%d.mp.R' % i, 'd%d.mm.R' % i]))
    def points(i): c = cs[i]; s = 'HD45.%s.certSetF K%d K%d K%d %s.c%d_pc %s.c%d_h %s.c%d_rR %s.c%d_rI %s.c%d_X %s.b%d Rg' % ((NS[c['form']],) + tuple(c['cfg'][:3]) + (own[i], i) * 6); return kit80(s) if c['S'] == 80 else s
    PAT = ('HD45.FPB.PairAtG %d %d' % (cls, b)) if std else 'HD45.FBS.PairAtGB %d %s %d' % (cls, BR, b); all_ = G['certs']
    kinds = sorted({'%s/%s' % (c['form'], ('S' if five(c) else 'C') + ('X' if split(c['form']) else '')) for c in all_})
    if region: where = '%s on the REGION %s of the cell (box T0), no theorem over the cell; ' % ('ONE PAIR (%d, %d)' % tuple(G['roots']) if p == 1 else '%d PAIRS of the roots %s' % (p, ' '.join(map(str, G['roots']))), G['region'] or 'whole')
    else: where = 'over the whole tile cell WDL1.cellD %s.C; ' % CB
    o = ['import GP3F.CellFaceV1', 'import HD45.FaceGroupLoc', 'import GP3F.GroupBoxV1', 'import GP3F.GroupBoxV2'] + ([] if std else ['import HD45.FaceBrS']) + (['import HD45.FaceBrT3'] if G['family'] == 'brT3' else []) + (['import ' + KIT80] if any(c['S'] == 80 for c in all_) else [])
    o += ['import ' + m for m in imports(all_, G)] + ([] if region else ['import ' + CB]) + ['import ' + m for m in G['kernel']] + [''] + OPTIONS + [
        HEADS['region' if region else 'group'] % dict(G, name=name, BR=BR, N=N, where=where, certs=len(all_), kinds=' '.join(kinds), chunk=chunk), '', 'namespace ' + name, '', OPEN, '', 'def T0 : LBox := ' + box6(T0[0] + T0[1]), '']
    o += ['noncomputable def cb_%d (n : Nat) : LBox := %s' % (k, tree(lo, hi, lambda q: '(%s)' % box6(boxes[q][0] + boxes[q][1]))) for k, (lo, hi) in enumerate(parts)]
    o += ['noncomputable def cb (n : Nat) : LBox := cond (Nat.blt n %d) %s (%s)' % (N, over(0, len(parts), lambda k: '(cb_%d n)' % k), box6([0] * 6)), '', 'def s : STree := ' + cuts(list(range(N)), boxes, *T0), '']
    leaf = [l['certs'] for l in G['leaves']]; joined = lambda f: lambda q: '[%s]' % ', '.join(f(i) for i in leaf[q])
    o += ['noncomputable def LfL_%d (n : Nat) : List (List SepDat) := %s' % (k, tree(lo, hi, joined(gaps))) for k, (lo, hi) in enumerate(parts)]
    o += ['noncomputable def LfL (n : Nat) : List (List SepDat) := cond (Nat.blt n %d) %s []' % (N, over(0, len(parts), lambda k: '(LfL_%d n)' % k)), 'noncomputable def Lf (n : Nat) (i : Fin %d) : List SepDat := (LfL n).getD i.val []' % p, '',
          '/-- the blocks of the certificates (over their own boxes) on the points of the region `Rg` -/']
    o += ['noncomputable def SfL_%d (Rg : ℝ → ℝ → ℝ → Prop) (n : Nat) : List (Set RG.BK) := %s' % (k, tree(lo, hi, joined(points))) for k, (lo, hi) in enumerate(parts)]
    o += ['noncomputable def SfL (Rg : ℝ → ℝ → ℝ → Prop) (n : Nat) : List (Set RG.BK) := cond (Nat.blt n %d) %s []' % (N, over(0, len(parts), lambda k: '(SfL_%d Rg n)' % k)),
          'noncomputable def Sf (Rg : ℝ → ℝ → ℝ → Prop) (n : Nat) (i : Fin %d) : Set RG.BK := (SfL Rg n).getD i.val ∅' % p, '', '/-- the statement at one common box -/', 'def LP (Rg : ℝ → ℝ → ℝ → Prop) (n : Nat) : Prop := ∀ i : Fin %d, %s (Lf n i) (cb n) (Sf Rg n i) Rg' % (p, PAT), '']
    PAG = {'GZ': 'GZ', 'MZ1': 'MZ1', 'MZ2': 'MZ2', 'HZ': 'BZ0', 'NZ1': 'BZ1', 'NZ2': 'BZ2'}
    def slot(n, i):
        same, l = G['leaves'][n]['box'] == cs[i]['box'], '%s.l%d Rg' % (own[i], i)
        if std:
            t = ('HD45.%s.pairAtG_of_S _ _ _ _ _ (%s)' % (NS[cs[i]['form']], l)) if split(cs[i]['form']) else 'HD45.FPB.pairAtG_%s _ _ _ _ _ (%s)' % (PAG[cs[i]['form']], l)
            return t if same else 'GP3F.GB.pairAtG_box (%s) (cb %d) (by decide +kernel)' % (t, n)
        return l if same else 'HD45.FBS.pairAtGB_boxB %s.b%d (cb %d) (%s) (by decide +kernel)' % (own[i], i, n, l)
    def proof(lo, hi):
        if hi - lo == 1: return '(GP3F.GB2.one (P := LP Rg) %d (GP3F.GB2.fin%d %s))' % (lo, p, ' '.join('(%s)' % slot(lo, i) for i in leaf[lo]))
        m = (lo + hi) // 2; return '(GP3F.GB2.two (P := LP Rg) (a := %d) (b := %d) (c := %d) %s %s)' % (lo, m, hi, proof(lo, m), proof(m, hi))
    def whole(c0, c1):
        if c1 - c0 == 1: return '(lg_%d Rg)' % c0
        m = (c0 + c1) // 2; return '(GP3F.GB2.two (P := LP Rg) (a := %d) (b := %d) (c := %d) %s %s)' % (parts[c0][0], parts[m][0], parts[c1 - 1][1], whole(c0, m), whole(m, c1))
    for k, (lo, hi) in enumerate(parts): o += ['theorem lg_%d (Rg : ℝ → ℝ → ℝ → Prop) : ∀ n, %d ≤ n → n < %d → LP Rg n :=' % (k, lo, hi), '  ' + proof(lo, hi), '']
    o += ['theorem leafG (Rg : ℝ → ℝ → ℝ → Prop) : ∀ n < %d, ∀ i : Fin %d, %s (Lf n i) (cb n) (Sf Rg n i) Rg :=' % (N, p, PAT), '  fun n hn => %s n (Nat.zero_le n) hn' % whole(0, len(parts)), '', 'theorem tree_ok : HD45.PHDB.treeBb %d cb s T0 = true := by decide +kernel' % N, '']
    if region: return '\n'.join(o + ['end ' + name, '', '#print axioms %s.leafG' % name, '#print axioms %s.tree_ok' % name]) + '\n'
    reg = '(cellD %s.C)' % CB; gl = 'HD45.FPB.groupLoc_of_certsL %d %d' % (cls, b) if std else 'HD45.FBS.groupLoc_of_certsBL %d %s %d' % (cls, BR, b)
    o += ['theorem img_ok : imgD2 6 %s.C (GP3F.boxK T0) = true := by decide +kernel' % CB, '', '/-- **the group over the whole tile cell** (the body of HDP1.GroupLoc) -/',
          'theorem group (Wc : ℝ → ℝ → Prop) : ∀ (ρ2 ρ3 τ : ℝ), 0 < ρ2 → 0 < ρ3 → %s ρ2 ρ3 τ → Wc ρ2 ρ3 →' % reg, '      ∃ c ∈ HD45.FPB.certListG %d cb Lf, c.1.mem (1 / Real.sqrt ρ2) (Real.sqrt (ρ3 / ρ2)) τ ∧' % N,
          '        ∀ i, PairBody %d %s %d {x | ∃ n < %d, x ∈ Sf %s n i} (SepAny (c.2 i)) ρ2 ρ3 τ :=' % (cls, BR, b, N, reg),
          '  %s T0 %s s %d cb Lf (Sf %s) (HD45.PHDB.treeB_of_b %d cb s T0 tree_ok) (leafG %s) Wc %s (GP3F.cell_face %s.C T0 img_ok)' % (gl, reg, N, reg, N, reg, reg, CB), '', 'end ' + name, '', '#print axioms %s.group' % name]
    return '\n'.join(o) + '\n'

# ---------------- light modules and tops ----------------
LIGHT = {'HD45.FMZ1.checkFaceMZ1': ('GP3L.FMZ1.checkFaceMZ1', 'cMZ1'), 'HD45.FMZ2.checkFaceMZ2': ('GP3L.FMZ2.checkFaceMZ2', 'cMZ2'), 'HD45.FMZ1S.checkFaceMZ1S': ('GP3L.FMZ1S.checkFaceMZ1S', 'cMZ1S'), 'HD45.FMZ2S.checkFaceMZ2S': ('GP3L.FMZ2S.checkFaceMZ2S', 'cMZ2S'),
         'HD45.FBZ1.checkFaceNZ1': ('GP3L.FBZ1.checkFaceNZ1', 'cNZ1'), 'HD45.FBZ2.checkFaceNZ2': ('GP3L.FBZ2.checkFaceNZ2', 'cNZ2'), 'HD45.FSC.memC': ('GP3L.FSC.memC', 'mC'), 'HD45.FSCX.memCX': ('GP3L.FSCX.memCX', 'mCX')}
KERNEL = ' := by decide +kernel'

def light_and_top(t, splitter):
    """a kernel module divided: the numbers and the kernel checks over the small library GP3L (GP3F.KL4), the statements and lemmas over them (GP3F.KG4), all names as before; splitter = version of the
    program that divided it first (it stands in the head)"""
    i = t.index('/-!'); j = t.index('-/', i) + 2; head, doc, rest = t[:i].split('\n'), t[i:j], t[j:]; opts = [x for x in head if x.startswith('set_option')]; s80 = ['import ' + KIT80] if 'import ' + KIT80 in head else []; branch = [x for x in head if x.startswith('import HD45.FaceSPair')]
    ns = re.search(r'^namespace (\S+)$', rest, re.M).group(1); kl = ns.replace('GP3F.KG4.', 'GP3F.KL4.'); op = re.search(r'^open .*$', rest, re.M).group(0); light, top, pr, seen = [], [], [], {}
    items = re.findall(r'^\S.*(?:\n[ \t].*)*', rest[rest.index(op) + len(op):], re.M)
    for q in items:
        l = q.split('\n')[0]; k = re.match(r'(?:noncomputable )?def (c\d+_\w+|R[pm]\d+) ?:', l)
        if l.startswith('-- certificate'): light.append(q); top.append(q)
        elif l == 'end ' + ns: pass
        elif l.startswith('#print axioms '): pr.append(l)
        elif k: light.append(q)
        elif re.match(r'theorem c\d+_ok : ', l): n, a = re.match(r'theorem c(\d+)_ok : (\S+) ', l).groups(); b, br = LIGHT[a]; light.append(q.replace('theorem c%s_ok : %s ' % (n, a), 'theorem c%s_lk : %s ' % (n, b), 1)); top.append(q[:-len(KERNEL)] + ' :=\n  (GP3L.Br.%s %s).trans c%s_lk' % (br, ' '.join('_' * 21), n)); seen[n] = 1
        elif re.match(r'def b\d+ : LBox := ', l) or re.match(r'theorem l\d+ \(Rg : ', l): top.append(q)
        elif re.match(r'def m[pm]\d+ : HD45\.FSC\.MemC := ', l): a, n = re.match(r'def (m[pm])(\d+) ', l).groups(); light.append(q.replace('def %s%s : HD45.FSC.MemC := ' % (a, n), 'def %sl%s : GP3L.FSC.MemC := ' % (a, n), 1)); top.append('def %s%s : HD45.FSC.MemC := GP3L.Br.toM %sl%s' % (a, n, a, n))
        elif re.match(r'def d\d+ : HD45\.FSC\.DatC := ', l): n = re.match(r'def d(\d+) ', l).group(1); light.append(re.sub(r', (m[pm])(\d+), (m[pm])(\d+)⟩$', r', \1l\2, \3l\4⟩', q).replace('def d%s : HD45.FSC.DatC := ' % n, 'def dl%s : GP3L.FSC.DatC := ' % n, 1)); top.append('def d%s : HD45.FSC.DatC := GP3L.Br.toD dl%s' % (n, n))
        elif re.match(r'theorem m\d+_ok : ', l): n, a = re.match(r'theorem m(\d+)_ok : (\S+) ', l).groups(); b, br = LIGHT[a]; e = ' d%s = true%s' % (n, KERNEL); light.append(q[:-len(e)].replace('theorem m%s_ok : %s ' % (n, a), 'theorem m%s_lk : %s ' % (n, b), 1) + ' dl%s = true%s' % (n, KERNEL)); top.append(q[:-len(KERNEL)] + ' :=\n  (GP3L.Br.%s _ _ _ _ _).trans m%s_lk' % (br, n))
        else: raise ValueError('unknown line ' + l[:60])
    small = 'open ' + ' '.join(x for x in op.split()[1:] if x in ('HA1.GK', 'HA1.GK.TM2', 'C143L1', 'MixTM5', 'MixTMKits5', 'FLW494', 'L8B.F1.Iv'))
    a = ['import GP3L.LightV1', 'import FLW494.EncV2', 'import MixTMKitLok160V1'] + s80 + [''] + opts + ['', HEADS['light'] % dict(light=kl, name=ns, splitter=splitter), '', 'namespace ' + ns, '', small, '']
    b = ['import ' + kl, 'import GP3L.BridgeV1'] + branch + ['import WDL1.BoxW'] + s80 + [''] + opts + ['', doc, HEADS['top'] % dict(light=kl, name=ns, splitter=splitter), '', 'namespace ' + ns, '', op, '']
    return '\n'.join(a + light + ['', 'end ' + ns, ''] + ['#print axioms %s.%s%s_lk' % (ns, y, x) for x in sorted(seen, key=int) for y in 'cm'] + ['']), '\n'.join(b + top + ['', 'end ' + ns, ''] + pr + [''])

# ---------------- a large group in parts ----------------
def group_in_parts(t, depth=None):
    """the module of a large group cut into A (boxes, tree), F<k> (sets), D (joined), L<k> (lemmas) and the last one; every declaration unchanged -> {module: text}; depth = recursion depth of A where the usual one was too small"""
    L = t.split('\n'); imp = [l for l in L if l.startswith('import ')]; kernel = [l for l in imp if re.match(r'import GP3F\.KG[34]\.', l)]; base = [l for l in imp if l not in kernel]; opts = [l for l in L if l.startswith('set_option ')]; ns = next(l for l in L if l.startswith('namespace ')); op = next(l for l in L if l.startswith('open ')); S = ns.split()[1]; doc = next(l for l in L if l.startswith('/-! ')); decl = []; pend = []; cur = None
    for l in L[L.index(op) + 1:max(i for i, l in enumerate(L) if l == 'end ' + S)]:
        m = re.match(r'(?:noncomputable def|def|theorem) (\S+)', l)
        if m: cur = [m.group(1), pend + [l]]; decl.append(cur); pend = []
        elif l.startswith('/--'): pend = [l]; cur = None
        elif l == '': cur = None
        elif cur is not None: cur[1].append(l)
        else: pend.append(l)
    D = {n: '\n'.join(x) for n, x in decl}; K = sum(re.fullmatch(r'lg_\d+', n) is not None for n in D); out = {}
    def put(name, imports, names, what, tail=''): out[name] = '\n'.join(imports) + '\n\n' + '\n'.join(opts) + '\n\n' + HEADS['last' if name == S else 'part'] % dict(name=name, what=what, whole=S, joined=doc[4:].rstrip(' -/').replace('-/', '')) + '\n\n' + ns + '\n\n' + op + '\n\n' + '\n\n'.join(D[n] for n in names) + '\n\nend ' + S + '\n' + tail
    usual = opts; opts = [re.sub(r'(maxRecDepth) \d+', r'\1 %d' % depth, l) for l in opts] if depth else opts
    put(S + '.A', base + kernel[:1], ['T0'] + ['cb_%d' % k for k in range(K)] + ['cb', 's', 'tree_ok', 'img_ok'], 'root box, boxes, tree and the two tree tests'); opts = usual
    for k in range(K): used = sorted(set(re.findall(r'GP3F\.KG[34]\.[A-Za-z0-9_]+\.M\d+', D['LfL_%d' % k] + D['SfL_%d' % k])), key=lambda m: int(m.rsplit('.M', 1)[1])); put('%s.F%d' % (S, k), base + ['import ' + m for m in used], ['LfL_%d' % k, 'SfL_%d' % k], 'gap lists and certificate sets %d' % k)
    put(S + '.D', ['import %s.A' % S] + ['import %s.F%d' % (S, k) for k in range(K)], ['LfL', 'Lf', 'SfL', 'Sf', 'LP'], 'the joined gap lists, sets and the statement at one box')
    for k in range(K): put('%s.L%d' % (S, k), ['import %s.D' % S], ['lg_%d' % k], 'leaf theorems %d' % k)
    put(S, ['import %s.D' % S] + ['import %s.L%d' % (S, k) for k in range(K)], ['leafG', 'group'], 'all leaves and the group theorem', '\n#print axioms %s.group\n' % S); return out
