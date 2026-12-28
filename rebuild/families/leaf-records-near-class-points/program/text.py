"""The Lean text of a module out of the certificates of its leaves"""
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'forms'))
os.environ['PYLIB'] = os.path.join(HERE, 'forms')
os.environ['E0PROG'] = os.environ['EC0PROG'] = os.path.join(HERE, '..', 'data', 'programs.txt')
import eb_leaf_v1 as E1
import gen_mod_v1 as GM
import gen_c0b_v1 as CB
import gen_c0p_v1 as CP
import w_c0a as CA
import w_a as EA
import gen_pair_v3 as GP

HD = ['', 'set_option autoImplicit false', 'set_option maxHeartbeats 4000000', 'set_option maxRecDepth 100000', '']
C5 = ('ok', 'symR', 'symE', 'symCp', 'symCm', 'symKp', 'symKm')
FORM = {  # kind: (words in the head line, names behind 'open', theorems whose axioms are printed)
    'B': ('s0ePlace1, functions of s0eZone2 gen_mod_v1.py): record theorems of %d single chart-B leaves of zone %s', 'D3PTM.EB PTM S0EREC', ('ok', 'symR', 'symE', 'symC', 'symK')),
    'A': ('s0ePlace1, batch_ea_v1.py): record theorems of %d chart-A leaves of zone %s', 'D3PTM.EB PTM S0EREC S0EREC.EA', ('ok', 'symR', 'symE', 'symCR', 'symKR', 'symCL', 'symKL')),
    'P': ('pairLeafE2): record theorems of %d ordinary chart-B pair leaves of zone %s', 'D3PTM.EB D3PTM.EPair PTM S0EREC', GP.THS),
    'C': ('s0ePlace1, gen_c0b_v1.py): record theorems of %d chart B leaves of the C0 zone %s', 'D3PTM.EB PTM S0EREC S0EREC.EA S0EREC.EB0', C5),
    'Q': ('s0ePlace1, gen_c0p_v1.py): record theorems of %d chart B leaves with a pair of the C0 zone %s', 'D3PTM.EB D3PTM.EPair D3PTM.EBD PTM S0EREC S0EREC.EA S0EREC.EB0 S0E0', C5[:1] + ('okP', 'okS') + C5[1:] + ('symX', 'symP')),
    'D': ('s0ePlace1, gen_c0a_v1.py): record theorems of %d chart A leaves of the C0 zone %s', 'D3PTM.EB PTM S0EREC S0EREC.EA', ('ok', 'symR', 'symE', 'spR', 'spL', 'smR', 'smL'))}


def zone_of(name, kind):
    z = re.match(r'(E\d+)', name).group(1)
    return z + ('c' if kind == 'C' and 'cm' in name else 'p' if kind == 'Q' else '')


def sym_of(name, kind):
    z = zone_of(name, kind)
    return {'B': 'Sym' + z, 'A': 'SymA' + z, 'C': 'SymB' + z, 'Q': 'SymP' + z, 'D': 'SymA' + z}.get(kind)


def head(name, kind, n):
    z, (w, op, _) = zone_of(name, kind), FORM[kind]
    if kind == 'P': k = '5' if z in ('E421', 'E422', 'E423') else '4' if z[:2] == 'E4' else ''; imp = ['import S0EREC.PairFastV1', 'import S0EREC.PairSym' + (k or 'V1'), 'import S0EREC.SymPairs' + k]
    else: imp = ['import S0EREC.' + sym_of(name, kind)]
    return imp + HD + ['/-! # S0EREC.%s (%s -/' % (name, w % (n, z)), '', 'namespace S0EREC.%s' % name, '', 'open ' + op, '']


def foot(name, kind, labels): return ['end S0EREC.%s' % name, ''] + ['#print axioms S0EREC.%s.%s.%s' % (name, x, t) for x in labels for t in FORM[kind][2]]


class Sym:
    def __init__(self, sym, T): self.s, self.T = sym, T
    def get(self, k, pat): return '%s.%s%d' % (self.s, k, self.T[k][pat])


class Patterns:
    """numbers of the exponent patterns, one table for each pattern module"""
    def __init__(self, path):
        J = json.load(open(path)); self.p = {m: {k: {tuple(tuple(x) for x in json.loads(q)): n for q, n in d.items()} for k, d in v.items()} for m, v in J['numbers'].items()}
        self.x = {m: {tuple(json.loads(q)): n for q, n in v.items()} for m, v in J['pair patterns'].items()}; GP.PAT = J['pairs']


_P = []


def leaf(name, kind, lab, rec, kill):
    if not _P: _P.append(Patterns(os.path.join(HERE, '..', 'data', 'patterns.json')))
    P, o, s = _P[0], [], sym_of(name, kind)
    if kind == 'B': GM.leaf(o, Sym(s, P.p[s]), name, lab, rec, kill)
    elif kind == 'A': EA.sym, EA.T = s, P.p[s]; EA.leaf(o, lab, rec, kill)
    elif kind == 'P': GP.CUT = (28, 16384) if name[:2] == 'E4' or name in ('E302q001', 'E102q077') else (16, 1024); GP.leaf(o, lab, rec, kill)
    elif kind == 'D': CA.T.clear(); CA.T.update(P.p[s]); CA.leaf(o, s, lab, rec, kill)
    else:
        CB.T.clear(); CB.T.update({k: P.p[s].get(k, {}) for k in CB.KEYS})
        if kind == 'C': CB.leaf(o, s, lab, rec, kill)
        else: CP.PS.clear(); CP.PS.update(P.x[s]); CP.leaf(o, s, lab, rec, kill)
    return o


def module(name, kind, leaves): return '\n'.join(head(name, kind, len(leaves)) + [l for _, o in leaves for l in o] + foot(name, kind, [x for x, _ in leaves])) + '\n'
