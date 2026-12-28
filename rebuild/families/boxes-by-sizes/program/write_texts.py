#!/usr/bin/env python3
"""Writes the Lean texts of the modules OLTH.*, OLTS*.G* and OLTF*.G* from the tables in data/.

  python3 program/write_texts.py MODULE OUT         one text: OUT/<path of the module>.lean
  python3 program/write_texts.py --all OUT [JOBS]   all texts (some 32 GB)
  python3 program/write_texts.py --sums [JOBS]      MODULE TAB SHA-256 of its text, for all modules; writes no file
  python3 program/write_texts.py --names            the names of all modules

Python 3.8 or later without further packages, and the program zstd. Reads only the folder data/ beside it.

THE TABLES. data/huge.tsv.zst, data/whole.tsv.zst and data/pieces.tsv.zst hold one line for each module, sorted by name, with TAB
between the fields. `zstd -dc` prints a whole table. data/blocks.tsv says where the block of a module begins, so that one text
needs only one block: table, first module of the block, first byte, number of bytes.

WORDS. A certificate MixTMCert<name>.c<k> (module MixTMCensus<name>) encloses solutions of the equations on a box; it has two lifts,
A and B (the sign of one square root). In the tables it is written <name>.c<k>A or <name>.c<k>B. A tree cuts the box into halves;
each end of the tree has a leaf, and a leaf is a record of numbers that Lean checks:
  leaf    path;exL;shs;rows;last      path as Lean text; exL and shs integers; rows separated by commas, six integers each; last =
          the nine rational numbers c d g t1 ta ka kl ql qh, written 5 or -5 or 5/7
  leaves  leaf|leaf|..
  huge    module, kit (160 or 192 binary digits), tree, leaves                                  one lift, form for very large boxes
  whole   module, kit, then for every lift: lift, name of its literal, check (2 or 3) and leaves in a group, tree, leaves
  pieces  module, kit, then for every lift: lift, name of its literal, wider radii (or empty), pieces
          pieces are separated by #, their parts by !: path, centre, half widths, x0, Y0, rR, rI, tree, leaves; each piece carries
          its own finer certificate on a part of the box
A name of a literal that begins with * stands for *_lit_<name>_c<k>.
"""
import bisect, hashlib, os, subprocess, sys

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
OPEN = ('open MixTM5 MixTMC6 MixTMS %s MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.Chk MixHoTM.KG MixHoTM.KEval MixHoTM.DblKit MixHoTM.DblRestr '
        'MIXC T85BP1 MixFact MixSE C1PL CBL1.DeadNoDc HA1.GK DQ1bBK.DF DQ1bBK.DFU DQ1bBK.DFLt DQ1bBK.DFR DQ1bBK.PH1')
KIT = {160: 'MixTMKits5', 192: 'MixTMKitsW192'}
OPTIONS = ['', 'set_option autoImplicit false', 'set_option maxRecDepth 200000', 'set_option maxHeartbeats 0', '']
TRY = 'by first | fast_decide | decide +kernel'
LAST = ('c', 'd', 'g', 't1', 'ta', 'ka', 'kl', 'ql', 'qh')
CKPROOF = '''open Lean Elab Term in
/-- the proof inside a census datum: last argument of the application `factData ..` -/
local elab (name := ckpS_@NAME@) "ckproof% " n:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo n
  let some v := (← getConstInfo c).value? | throwError "ckproof: no value"
  return v.getAppArgs.back!
'''
# the first comment of a text (one line); Lean stores it in the compiled file, so its words stay as they were
HEAD_HUGE = ('/-! %s (closeSurf1b, szh_write_v1.py; owner p1cls2, input 3): the huge census certificate %s, lift %s, whole: one tree of %d boxes '
             'with the size leaf of the chart huge (coreFar1, CFDH.SZHV1; the rule by sizes of e1Far2, or m5 / m1 not real and positive). '
             'Every label, no hypothesis. Standard axioms only. -/')
HEAD_WHOLE = ('/-! %s (p1cls2h1h1b, sz/size/pk_box_v1.py; owner p1cls2, input 3): %d lift(s) killed on the census certificate itself by one tree of boxes '
              'with the leaf by sizes (P1SZE.keS2 / CS1SZ.keS3: the rule by sizes of e1Far2, E1FLC.killed_of_massQ, or m5 / m1 not real and positive). '
              'Standard axioms only. -/')
HEAD_PIECES = ('/-! %s (p1cls2h1h1b, sz/size/mk_fresh_v1.py; owner p1cls2, input 3): %d lift(s) closed by the leaf by sizes (CS1SZ.keS3) '
               'on fresh tight certificates inside the census tube, join P1SZE.kill_pieces_e. Standard axioms only. -/')


# ---- numbers and leaves -------------------------------------------------------------------------------------------------------
def nat(s): return '(nat_lit %s)' % s
def integer(s): return '(Int.negSucc (nat_lit %d))' % (-int(s) - 1) if s[0] == '-' else '(Int.ofNat (nat_lit %s))' % s
def plain(s): return '(%s)' % s if s[0] == '-' else s
def last(s): return '(%s)' % s.replace('/', ' / ') if '/' in s else s
def plains(s): return '[%s]' % ', '.join(map(plain, s.split()))


def pairs(s):
    v = [plain(x) for x in s.split()]
    return '[%s]' % ', '.join('(%s, %s)' % (v[i], v[i + 1]) for i in range(0, len(v), 2))


def leaf(s):
    path, ex, sh, rows, end = s.split(';')
    rw = []
    for r in rows.split(','):
        i, a, b, e, p, q = r.split(' ')
        rw.append('(%s, %s, %s, %s, %s, %s)' % (nat(i), integer(a), integer(b), nat(e), nat(p), nat(q)))
    return '{ path := %s, exL := [%s], shs := [%s], rows := [%s], %s }' % (
        path, ', '.join(map(integer, ex.split(' '))), ', '.join(map(nat, sh.split(' '))), ', '.join(rw), ', '.join('%s := %s' % (k, last(v)) for k, v in zip(LAST, end.split(' '))))


def names(lift):
    """<name>.c<k>A -> constant, name for the namespace, A or B, `false` or `true`, the constant of the light sheet"""
    base, k = lift[:-1].split('.')
    return 'MixTMCert%s.%s' % (base, k), '%s_%s' % (base, lift.split('.')[1]), lift[-1], *(('false', 'DQ1bBK.DF.SCi') if lift[-1] == 'A' else ('true', '(-DQ1bBK.DF.SCi)'))


def literal(con, s): return '%s_lit_%s' % (s[1:], con[len('MixTMCert'):].replace('.', '_')) if s[:1] == '*' else s
def groups(n, g): return [list(range(i, min(n, i + g))) for i in range(0, n, g)]


# ---- OLTH: one very large box, its own certificate ------------------------------------------------------------------------------
def huge(module, kit, tree, leaves):
    key = module[len('OLTH.'):]
    base, k = key.rsplit('_', 1)
    con, _, lf, b, c = names(base + '.' + k)
    lv = leaves.split('|')
    L = '[%s]' % ', '.join('a%d' % i for i in range(len(lv)))
    data = '{0}_pc {0}_h {0}_rR {0}_rI {0}_nw.1'.format(con)
    return '\n'.join(
        ['import CFDH.SZHV1', 'import CFX23.JoinV1', 'import SWXC.CentreV2', 'import SMJ.FastV1', 'import MixTMKitLok%sV1' % kit, 'import MixTMCensus' + base] + OPTIONS +
        [HEAD_HUGE % (module, con, lf, len(lv)), 'namespace ' + module, OPEN % KIT[int(kit)] + ' PHCR PHSZ PHZ1 CFD9', '', 'noncomputable def t : CBL1.DeadNoDc.DT := ' + tree] +
        ['noncomputable def a%d : P1SZE.LeafSZ := %s' % (i, leaf(a)) for i, a in enumerate(lv)] +
        ['theorem hcov : (CBL1.DeadNoDc.leafPaths t).all (fun p => (%s : List P1SZE.LeafSZ).any (fun y => decide (P1SZE.LeafSZ.path y = p))) = true := %s' % (L, TRY),
         'theorem hchk : (%s : List P1SZE.LeafSZ).all (CFDHS.chkSZH K12 K7 K8 K5 K5_lok %s %s) = true := by fast_decide' % (L, data, c),
         'theorem hl : {0}_pc.length = 3 ∧ {0}_nw.1.length = 6 ∧ {0}_rR.length = 6 ∧ {0}_rI.length = 6 := by first | decide +kernel | exact of_decide_eq_true (by fast_decide)'.format(con), '',
         '/-- **no end in the whole huge certificate cell** of %s_data, lift %s, every label, no hypothesis -/' % (con, lf),
         'theorem kill : RG.RestBoxKillAll (P1H1B.HG.CellH %s_data %s) :=' % (con, b),
         '  CFDHS.certCell_kill_szH %s_data K12 K8 K7 K5 K12_lok K7_lok K5_lok rfl rfl rfl rfl %s hl (fun _ _ _ _ h => h) %s t %s hcov hchk' % (con, data, b, L), '',
         'end ' + module, '', '#print axioms %s.kill' % module, ''])


# ---- OLTS and OLTF: several lifts in one module ---------------------------------------------------------------------------------
def frame(module, kit, imports, head, lifts, blocks):
    census = sorted({'import MixTMCensus' + x[:-1].split('.')[0] for x in lifts})
    T = ['import CFEV.MetaV7'] + imports + ['import SMJ.FastV1', 'import MixTMKitLok%sV1' % kit] + census + OPTIONS + [head % (module, len(lifts)), '', CKPROOF.replace('@NAME@', module.replace('.', '_')), '']
    for name, text in blocks: T += [text, '']
    return '\n'.join(T + ['#print axioms %s.kill' % name for name, _ in blocks] + [''])


def covered(pre, tree, gr, check, L):
    """the tree is covered by the leaves, and every leaf passes the check"""
    return ['theorem %shv : (CBL1.DeadNoDc.leafPaths %s).all (fun p => (%s : List (List P1SZE.LeafSZ)).flatten.any (fun x => decide (P1SZE.LeafSZ.path x = p))) = true := %s' % (pre, tree, L, TRY),
            'theorem %shl : ∀ x ∈ (%s : List (List P1SZE.LeafSZ)), x.all %s = true := by' % (pre, L, check), '  intro x hx', '  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx',
            '  rcases hx with ' + ' | '.join(['rfl'] * len(gr)), '  exacts [%s]' % ', '.join('%sc%d' % (pre, j) for j in range(len(gr)))]


def whole_lift(module, kit, lift, lit, how, tree, leaves):
    con, key, lf, b, c = names(lift)
    name = module + '.' + key
    check, size = how.split(' ')
    chk, root = {'3': ('CS1SZ.szChk3', 'CS1SZ.kill_root_s3'), '2': ('P1SZE.szChk2', 'P1SZE.kill_root_s2')}[check]
    lv = leaves.split('|')
    gr = groups(len(lv), int(size))
    L = '[%s]' % ', '.join('[%s]' % ', '.join('a%d' % i for i in g) for g in gr)
    data = '{0}_pc {0}_h {0}_rR {0}_rI'.format(con)
    ck = '(fun y => %s K5 K5_lok %s y (PHCR.castE9 K7 K5 (envB K12 K7 K8 %s %s_nw.1 (P1SZE.LeafSZ.path y))))' % (chk, c, data, con)
    T = ['namespace ' + name, OPEN % KIT[int(kit)], '', 'noncomputable def t : CBL1.DeadNoDc.DT := ' + tree]
    T += ['noncomputable def a%d : P1SZE.LeafSZ := %s' % (i, leaf(a)) for i, a in enumerate(lv)]
    T += ['theorem c%d : [%s].all %s = true := %s' % (j, ', '.join('a%d' % i for i in g), ck, TRY) for j, g in enumerate(gr)]
    T += covered('', 't', gr, ck, L)
    T += ['', '/-- **no end over the whole certificate box** of %s_data (%s), lift %s, every label, every sign choice, no hypothesis: %d boxes, m5 / m1 not real and positive or the rule by sizes -/' % (con, literal(con, lit), lf, len(lv)),
          'theorem kill : RG.RestBoxKillAll (DQ1bBK.DFR.CellDF %s_data %s) :=' % (con, b),
          '  %s %s_data K12 K7 K8 K4 K5 K12_lok K7_lok K5_lok rfl rfl rfl rfl %s %s_nw.1 %s_nw.2 (P2HB.KLS.partF (ckproof%% %s_data)) (fun _ _ _ _ h => h) %s t %s hv hl' % (root, con, data, con, con, con, b, L), '', 'end ' + name]
    return name, '\n'.join(T)


def whole(module, kit, *f):
    lifts = [f[i:i + 5] for i in range(0, len(f), 5)]
    checks = {x[2].split(' ')[0] for x in lifts}
    imports = (['import P1SZE.SizeLeafV2'] if '2' in checks else []) + (['import CS1SZ.SizeLeafV3'] if '3' in checks else [])
    return frame(module, kit, imports, HEAD_WHOLE, [x[0] for x in lifts], [whole_lift(module, kit, *x) for x in lifts])


def join(items):
    """[(path, name)] -> tree of the pieces and the term that puts their proofs together"""
    if len(items) == 1 and not items[0][0]: return '.leaf', items[0][1]
    a = items[0][0][0][0]
    lo, lp = join([(p[1:], n) for p, n in items if not p[0][1]])
    hi, hp = join([(p[1:], n) for p, n in items if p[0][1]])
    return '(.split %d %s %s)' % (a, lo, hi), '⟨%s, %s⟩' % (lp, hp)


def pieces_lift(module, kit, lift, lit, wide, pieces):
    con, key, lf, b, c = names(lift)
    name = module + '.' + key
    rR, rI = ('wR', 'wI') if wide else (con + '_rR', con + '_rI')
    box = '%s_pc %s_h %s %s' % (con, con, rR, rI)
    kits = 'K12 K7 K8 K4 K5 K12_lok K7_lok K5_lok'
    part = 'SMK1.TJE.PartE CS1SZ.keS3 %s %s %s_nw.1 %s' % (kits, box, con, c)
    enc = 'checkE K12 K7 K8 K4 K12_lok K7_lok 3 6 MixHoTM.RowsFM1.prog MixHoTM.RowsFM1.out'
    T = ['namespace ' + name, OPEN % KIT[int(kit)], '']
    if wide:
        w = wide.split(';')
        T += ['noncomputable def wR : List ℕ := ' + plains(w[0]), 'noncomputable def wI : List ℕ := ' + plains(w[1]), 'theorem w_le : CFEM.Wide.wleB %s_rR %s_rI wR wI = true := by decide +kernel' % (con, con),
              'theorem w_ok : %s %s_pc %s_h wR wI %s_nw.1 %s_nw.2 = true := %s' % (enc, con, con, con, con, TRY), '']
    done = []
    for i, piece in enumerate(pieces.split('#')):
        path, pc, h, x0, y0, r1, r2, tree, leaves = piece.split('!')
        v = 'p%d_' % i
        lv = leaves.split('|')
        gr = groups(len(lv), 10)
        L = '[%s]' % ', '.join('[%s]' % ', '.join('%sa%d' % (v, j) for j in g) for g in gr)
        own = '{0}pc {0}h {0}rR {0}rI'.format(v)
        ck = '(fun y => CS1SZ.szChk3 K5 K5_lok %s y (PHCR.castE9 K7 K5 (envB K12 K7 K8 %s %snw.1 (P1SZE.LeafSZ.path y))))' % (c, own, v)
        T += ['noncomputable def %spc : List ℤ := %s' % (v, plains(pc)), 'noncomputable def %sh : List ℤ := %s' % (v, plains(h)), 'noncomputable def %sx0 : List (ℤ × ℤ) := %s' % (v, pairs(x0)),
              'noncomputable def %sy0 : List (List (ℤ × ℤ)) := [%s]' % (v, ', '.join(map(pairs, y0.split(',')))), 'noncomputable def %srR : List ℕ := %s' % (v, plains(r1)), 'noncomputable def %srI : List ℕ := %s' % (v, plains(r2)),
              'noncomputable def {0}nw : List CT × List (List CT) := newton Ks 3 6 8 4 {0}pc {0}h {0}x0 {0}y0 MixHoTM.RowsFM1.prog MixHoTM.RowsFM1.out'.format(v), 'noncomputable def %st : CBL1.DeadNoDc.DT := %s' % (v, tree)]
        T += ['noncomputable def %sa%d : P1SZE.LeafSZ := %s' % (v, j, leaf(a)) for j, a in enumerate(lv)]
        T += ['theorem %sc%d : [%s].all %s = true := %s' % (v, j, ', '.join('%sa%d' % (v, a) for a in g), ck, TRY) for j, g in enumerate(gr)]
        T += ['noncomputable def %sL : List (List CS1SZ.keS3.L) := (%s : List (List P1SZE.LeafSZ))' % (v, L), 'theorem %shc : %s %s %snw.1 %snw.2 = true := %s' % (v, enc, own, v, v, TRY),
              'theorem %shpb : MixHoTM1h1.KInclK.parBk 3 %s %s_pc %s_h %spc %sh = true := %s' % (v, path, con, con, v, v, TRY),
              'theorem %shct : MixHoTM.KrawInclChk.contB K12 K8 K8 6 %s_nw.1 %snw.1 %s %srR %srI %s %s = true := %s' % (v, con, v, path, v, v, rR, rI, TRY)]
        T += covered(v, v + 't', gr, ck, L)
        T += ['theorem %sok : %s %s :=' % (v, part, path), '  SMK1.TJE.partE_of CS1SZ.keS3 {0}pc {0}h {0}rR {0}rI {0}nw {0}t {0}L {0}hc rfl {0}hpb {0}hct {0}hv {0}hl'.format(v), '']
        steps = [x.split(', ') for x in path.strip('[]').strip('()').split('), (') if x]
        done.append(([(int(a), u == 'true') for a, u in steps], v + 'ok'))
    tree, proof = join(done)
    check, inside = ('w_ok', '(fun _ _ _ _ h => CFEM.Wide.inXOf_wide w_le h)') if wide else ('(P2HB.KLS.partF (ckproof%% %s_data))' % con, '(fun _ _ _ _ h => h)')
    T += ['theorem hT : P2HB.KLS.SubT.All %s (fun path => %s path) := %s' % (tree, part, proof), '',
          '/-- **no end over the whole certificate box** of %s_data (%s), lift %s, every label, every sign choice, no hypothesis: %d piece(s) on fresh certificates, leaf by sizes -/' % (con, literal(con, lit), lf, len(done)),
          'theorem kill : RG.RestBoxKillAll (DQ1bBK.DFR.CellDF %s_data %s) :=' % (con, b),
          '  P1SZE.kill_pieces_e CS1SZ.keS3 %s_data %s rfl rfl rfl rfl %s %s_nw.1 %s_nw.2 %s %s %s %s hT' % (con, kits, box, con, con, check, inside, b, tree), '', 'end ' + name]
    return name, '\n'.join(T)


def pieces(module, kit, *f):
    lifts = [f[i:i + 4] for i in range(0, len(f), 4)]
    imports = ['import CS1SZ.SizeLeafV3', 'import P1SZE.SizeJoinV2'] + (['import CFEM.WideV1'] if any(x[2] for x in lifts) else [])
    return frame(module, kit, imports, HEAD_PIECES, [x[0] for x in lifts], [pieces_lift(module, kit, *x) for x in lifts])


# ---- tables ---------------------------------------------------------------------------------------------------------------------
FORM = {'huge': huge, 'whole': whole, 'pieces': pieces}


def text(form, line): return FORM[form](*line.split('\t'))


def blocks():
    with open(os.path.join(DATA, 'blocks.tsv')) as f: return [(q[0], q[1], int(q[2]), int(q[3])) for q in (l.rstrip('\n').split('\t') for l in f)]


def read(block):
    """the lines of one block"""
    with open(os.path.join(DATA, block[0] + '.tsv.zst'), 'rb') as f:
        f.seek(block[2])
        x = f.read(block[3])
    return subprocess.run(['zstd', '-dcq'], input=x, stdout=subprocess.PIPE, check=True).stdout.decode().split('\n')[:-1]


def find(module):
    B = blocks()
    for form in FORM:
        b = [x for x in B if x[0] == form]
        i = bisect.bisect_right([x[1] for x in b], module) - 1
        if i < 0: continue
        for line in read(b[i]):
            if line.startswith(module + '\t'): return form, line
    sys.exit('no module of this folder: ' + module)


def put(module, x, out):
    p = os.path.join(out, module.replace('.', '/') + '.lean')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w', encoding='utf-8', newline='\n') as f: f.write(x)


def one_block(job):
    block, out = job
    r = []
    for line in read(block):
        m = line.split('\t', 1)[0]
        x = text(block[0], line)
        if out is None: r.append('%s\t%s\n' % (m, hashlib.sha256(x.encode()).hexdigest()))
        else: put(m, x, out)
    return ''.join(r)


def main(a):
    if len(a) == 1 and a[0] == '--names':
        for b in blocks(): print('\n'.join(l.split('\t', 1)[0] for l in read(b)))
    elif a and a[0] in ('--all', '--sums') and len(a) > (a[0] == '--all'):
        import multiprocessing
        out = a[1] if a[0] == '--all' else None
        rest = a[2:] if out else a[1:]
        with multiprocessing.Pool(int(rest[0]) if rest else os.cpu_count()) as p:
            for r in p.imap(one_block, [(b, out) for b in blocks()]): sys.stdout.write(r)
    elif len(a) == 2 and not a[0].startswith('-'): put(a[0], text(*find(a[0])), a[1])
    else: sys.exit(__doc__)


if __name__ == '__main__': main(sys.argv[1:])
