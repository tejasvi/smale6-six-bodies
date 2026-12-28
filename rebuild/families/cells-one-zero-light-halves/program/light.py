"""light.py: the Lean text of one file BA2RL.<run>L<number>: for every cell of the group its integers, and the theorem `ok` that Lean's kernel proves by computing with them."""
import re
import kernel

HEAD = '''import PKLF.FastV3
import BA2RL.Cse%(chart)s

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! # BA2RL.%(run)sL%(no)04d: light certificates (PKL.Fast.rowRinF) of the row P cells %(first)s .. %(last)s of BA2RC.%(run)sB%(no)04d (light_rowp_v1.py) -/

open MixTM5 MixTMKitsW192 PKL PKL.Fast

'''
big = lambda v: 'nat_lit 0x%x' % v if v >= 10 ** 18 else '%d' % v          # numbers of 19 digits and more are written in base 16
nats = lambda L: '[' + ', '.join(map(big, L)) + ']'
monos = lambda D: '[' + ', '.join('(%d, %d, %d)' % m for m in kernel.monos(D)) + ']'
pairs = lambda st: '[' + ', '.join('(%s, %s)' % (big(int(p[0])), big(int(p[1]))) for p in st) + ']'


def cell_text(C, name, chart):
    """C: the certificate of kernel.py"""
    N = C['N']; T3, TP = 'List (Nat × Nat × Nat)', 'List (List (Nat × Nat))'
    f = [('ts6', T3, monos(C['DC'])), ('tsY', T3, monos(C['DY'])), ('radN', 'List Nat', nats(C['radN'])), ('rinN', 'List Nat', nats(C['rinN'])),
         ('pcs', 'List (List ((Nat × Nat × Nat) × Int))', '[' + ',\n  '.join('[' + ', '.join('((%d, %d, %d), (%d))' % (t[0], t[1], t[2], c) for t, c in cs) + ']' for cs in C['pcs']) + ']'),
         ('parSt', TP, '[' + ', '.join('[]' for _ in range(N)) + ']'), ('lamSt', TP, '[]'), ('cenSt', TP, '[' + ',\n  '.join(pairs(st) for st in C['cen_st']) + ']'),
         ('ySt', 'List (List (List (Nat × Nat)))', '[' + ',\n  '.join('[' + ', '.join(pairs(e) for e in row) + ']' for row in C['Y_st']) + ']')]
    return ('namespace BA2RL.%s\n' % name + ''.join('\nnoncomputable def %s : %s := %s\n' % t for t in f) +
            '\ntheorem ok : rowRinF K%d K%d 10 6 %d ts6 tsY pcs parSt lamSt cenSt ySt radN rinN %d BA2RL.Cse%s.prog2 BA2RL.Cse%s.out2 = true := by decide +kernel\nend BA2RL.%s\n' % (C['LR'], C['LM'], C['wd'], N, chart, chart, name))


def file_text(run, no, chart, names, certs):
    return HEAD % dict(chart=chart, run=run, no=no, first=names[0], last=names[-1]) + '\n'.join(cell_text(C, n, chart) for n, C in zip(names, certs))
