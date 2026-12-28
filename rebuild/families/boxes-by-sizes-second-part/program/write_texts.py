#!/usr/bin/env python3
"""Writes the Lean texts of the modules SMSH<letters><number>.<certificate>_c<k>A or ..B from the table in data/.

  python3 program/write_texts.py MODULE OUT         one text: OUT/<path of the module>.lean
  python3 program/write_texts.py --list NAMES OUT   the texts of all modules named in the file NAMES (one a line)
  python3 program/write_texts.py --all OUT [JOBS]   all texts
  python3 program/write_texts.py --sums [JOBS]      MODULE TAB SHA-256 of its text, for all modules; writes no file
  python3 program/write_texts.py --names            the names of all modules

Python 3.8 or later without further packages, and the program zstd. Reads only the folder data/ beside it.
This is the part of the program of the folder boxes-by-sizes that writes its modules OLTH; there the names of the modules begin otherwise.

THE TABLE. data/huge.tsv.zst holds one line for each module, sorted by name, with TAB between the fields. `zstd -dc` prints it. data/blocks.tsv says
where the block of a module begins, so that one text needs only one block: first module of the block, first byte, number of bytes.

WORDS. A certificate MixTMCert<name>.c<k> (module MixTMCensus<name>) encloses solutions of the equations on a box; it has two lifts, A and B (the sign
of one square root). A tree cuts the box into halves; each end of the tree has a leaf, and a leaf is a record of numbers that Lean checks:
  leaf    path;exL;shs;rows;last      path as Lean text; exL and shs integers; rows separated by commas, six integers each; last = the nine rational
          numbers c d g t1 ta ka kl ql qh, written 5 or -5 or 5/7
  line    module, kit (160 or 192 binary digits), tree, leaves separated by |
"""
import bisect, hashlib, os, subprocess, sys

DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'data')
OPEN = ('open MixTM5 MixTMC6 MixTMS %s MixHoTM.V0 MixHoTM.Sem MixHoTM.Eval MixHoTM.ChkE MixHoTM.Chk MixHoTM.KG MixHoTM.KEval MixHoTM.DblKit MixHoTM.DblRestr '
        'MIXC T85BP1 MixFact MixSE C1PL CBL1.DeadNoDc HA1.GK DQ1bBK.DF DQ1bBK.DFU DQ1bBK.DFLt DQ1bBK.DFR DQ1bBK.PH1')
KIT = {160: 'MixTMKits5', 192: 'MixTMKitsW192'}
OPTIONS = ['', 'set_option autoImplicit false', 'set_option maxRecDepth 200000', 'set_option maxHeartbeats 0', '']
TRY = 'by first | fast_decide | decide +kernel'
LAST = ('c', 'd', 'g', 't1', 'ta', 'ka', 'kl', 'ql', 'qh')
# the first comment of a text (one line); Lean stores it in the compiled file, so its words stay as they were
HEAD_HUGE = ('/-! %s (closeSurf1b, szh_write_v1.py; owner p1cls2, input 3): the huge census certificate %s, lift %s, whole: one tree of %d boxes '
             'with the size leaf of the chart huge (coreFar1, CFDH.SZHV1; the rule by sizes of e1Far2, or m5 / m1 not real and positive). '
             'Every label, no hypothesis. Standard axioms only. -/')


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
    key = module.split('.', 1)[1]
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


# ---- table -------------------------------------------------------------------------------------------------------------------------
def text(line): return huge(*line.split('\t'))


def blocks():
    with open(os.path.join(DATA, 'blocks.tsv')) as f: return [(q[0], int(q[1]), int(q[2])) for q in (l.rstrip('\n').split('\t') for l in f)]


def read(block):
    """the lines of one block"""
    with open(os.path.join(DATA, 'huge.tsv.zst'), 'rb') as f:
        f.seek(block[1])
        x = f.read(block[2])
    return subprocess.run(['zstd', '-dcq'], input=x, stdout=subprocess.PIPE, check=True).stdout.decode().split('\n')[:-1]


def put(module, x, out):
    p = os.path.join(out, module.replace('.', '/') + '.lean')
    q = '%s.%d' % (p, os.getpid())
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(q, 'w', encoding='utf-8', newline='\n') as f: f.write(x)
    os.replace(q, p)


def some(names, out):
    B = blocks()
    first, W = [b[0] for b in B], {}
    for m in names: W.setdefault(bisect.bisect_right(first, m) - 1, set()).add(m)
    for i, w in W.items():
        for line in read(B[i]) if i >= 0 else []:
            m = line.split('\t', 1)[0]
            if m in w:
                put(m, text(line), out)
                w.discard(m)
        if w: sys.exit('no module of this folder: ' + sorted(w)[0])


def one_block(job):
    block, out = job
    r = []
    for line in read(block):
        m = line.split('\t', 1)[0]
        x = text(line)
        if out is None: r.append('%s\t%s\n' % (m, hashlib.sha256(x.encode()).hexdigest()))
        else: put(m, x, out)
    return ''.join(r)


def main(a):
    if len(a) == 1 and a[0] == '--names':
        for b in blocks(): print('\n'.join(l.split('\t', 1)[0] for l in read(b)))
    elif len(a) == 3 and a[0] == '--list': some([l.strip() for l in open(a[1]) if l.strip()], a[2])
    elif a and a[0] in ('--all', '--sums') and len(a) > (a[0] == '--all'):
        import multiprocessing
        out = a[1] if a[0] == '--all' else None
        rest = a[2:] if out else a[1:]
        with multiprocessing.Pool(int(rest[0]) if rest else os.cpu_count()) as p:
            for r in p.imap(one_block, [(b, out) for b in blocks()]): sys.stdout.write(r)
    elif len(a) == 2 and not a[0].startswith('-'): some([a[0]], a[1])
    else: sys.exit(__doc__)


if __name__ == '__main__': main(sys.argv[1:])
