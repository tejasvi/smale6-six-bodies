"""Small pieces of Lean text."""
import json
import os
import sys
sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
import twin_numbers as MT

def ins_lean(t):
    op = t[0]
    if op == 'var':
        return '.var %d' % t[1]
    if op == 'cst':
        return '.cst (%d) (%d)' % (t[1], t[2])
    if op in ('add', 'sub', 'mul'):
        return '.%s %d %d' % (op, t[1], t[2])
    if op == 'neg':
        return '.neg %d' % t[1]
    if op == 'kmul':
        return '.kmul %d (%d) (%d)' % (t[1], t[2], t[3])
    if op == 'pow':
        return '.pow %d %d' % (t[1], t[2])
    if op == 'cstD':
        return '.cstD (%d) (%d) %d' % (t[1], t[2], t[3])
    raise ValueError(t)

def pairs_lean(st):
    return '[' + ', '.join(('(%d, %d)' % (int(p[0]), int(p[1])) for p in st)) + ']'

def monos_lean(D):
    return '[' + ', '.join(('(%d, %d, %d)' % m for m in MT.monos(D))) + ']'
HDR = ['set_option autoImplicit false', 'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '']
OPEN = 'open MixHoTM.V0 MixHoTM.Eval MixHoTM.ChkE MixTM5 MixTMS MixTMKitsW192 PK2'
