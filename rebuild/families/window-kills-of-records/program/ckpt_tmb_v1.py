#!/usr/bin/env python3
"""ckpt_tmb_v1.py:

The stage-2 program P = JK2KG.KC.compileProg ps (twin: gen_ebcell_v1.kc_compile, tuples 'v' / 'c' / 'd' / 'a' / 's' / 'm' / 'n' / 'k' /
'p' / 'i' / 'j' / 'r') is split at n = the first instruction (index >= 24) that reads the dirty input registers 8 / 13 / 14 (t and the two
label roots) or the environment.  The box check (SymTM.KC.boxCk4 / boxCk4R) runs P.take n once per box cell on the stage-2 environment
of the t-cell (0, 0) and compares the literal registers; the base registers do not depend on the t-cell, so ANY t-cell's stage-2
environment gives the same literals here (the dirty slots are never read below n).
API (twin objects from symtm_exact_v1: Aff = (c, a, r), CT = (PM, PM), PM = namedtuple v e bd):
  ins_reads(ins)                    registers read by one instruction (the Lean SymTM.KC.insReads)
  n_split(prog, dirty=(8, 13, 14))  the split index n
  need_regs(prog, n, hull_regs)     sorted registers r in [24, n) read by prog[n:] or listed in hull_regs (the hs2 registers)
  sparse(regs2, need)               [(r, regs2[r])]
  lean_aff(x)                       Lean text of an Aff literal
  box_text(name_n, name_sp, n, sp)  Lean lines: def <name_n> : Nat := n and def <name_sp> : List (Nat × SymTM.Aff) := [...]
  mono_base(K, d, D, box, ks, huge, prog, tcell, frame='plain', n=None, hull_regs=())
Leaf use in Lean: SymTM.KC.monoStage1B4_of_ckpt K hK ps huge d cell ks tc ht ckN (SymTM.KC.tmBOfSparse 24 (ckN - 24) ckSp) hs2 boxOK
(by decide +kernel), boxOK : SymTM.KC.boxCk4 K hK ps huge d cell ks ckN (SymTM.KC.tmBOfSparse 24 (ckN - 24) ckSp) = true."""
import sys

sys.set_int_max_str_digits(0)

DIRTY = (8, 13, 14)


def ins_reads(ins):
    t = ins[0]
    if t in ('a', 's', 'm'):
        return [ins[1], ins[2]]
    if t in ('n', 'k', 'p', 'i', 'j', 'r'):
        return [ins[1]]
    if t in ('v', 'c', 'd'):
        return []
    raise ValueError(t)


def n_split(prog, dirty=DIRTY):
    for i in range(24):
        assert prog[i] == ('v', i), (i, prog[i])
    for i in range(24, len(prog)):
        ins = prog[i]
        if ins[0] == 'v' or any(r in dirty for r in ins_reads(ins)):
            return i
    return len(prog)


def need_regs(prog, n, hull_regs=()):
    need = set()
    for ins in prog[n:]:
        for r in ins_reads(ins):
            if 24 <= r < n:
                need.add(r)
    for r in hull_regs:
        if 24 <= r < n:
            need.add(r)
    return sorted(need)


def sparse(regs2, need):
    return [(r, regs2[r]) for r in need]


def lean_int(v):
    return '(%d)' % v if v < 0 else '%d' % v


def lean_pm(p):
    assert p.e >= 0 and p.bd >= 0, p
    return '⟨%s, %d, %d⟩' % (lean_int(p.v), p.e, p.bd)


def lean_ct(c):
    return '(%s, %s)' % (lean_pm(c[0]), lean_pm(c[1]))


def lean_aff(x):
    c, a, r = x
    assert r >= 0
    return '⟨%s, [%s], %d⟩' % (lean_ct(c), ', '.join('none' if t is None else 'some %s' % lean_ct(t) for t in a), r)


def box_text(name_n, name_sp, n, sp):
    out = ['def %s : Nat := %d' % (name_n, n)]
    if not sp:
        out.append('noncomputable def %s : List (Nat × SymTM.Aff) := []' % name_sp)
    else:
        out.append('noncomputable def %s : List (Nat × SymTM.Aff) := [' % name_sp)
        for k, (r, x) in enumerate(sp):
            out.append('  ((%d : Nat), (%s : SymTM.Aff))%s' % (r, lean_aff(x), ',' if k + 1 < len(sp) else ']'))
    return out


def mono_base(K, d, D, box, ks, huge, prog, tcell, frame='plain', n=None, hull_regs=()):
    import ebaff_batch_v1 as BB
    X, M1, M2 = BB.X, BB.M1, BB.M2
    BB.LABELS[0] = True
    BB.FRAME[0] = frame
    o = [box[0][0] - D['pc'][0], box[0][1] - D['pc'][1]]
    hb = [box[1][0], box[1][1]]
    O = X.AffOps(K, M2.radM2(K, d))
    env = BB.env3(K, d, o, hb, ks, tcell)
    if env is None:
        return None
    regs1, f1 = X.akvalues(O, env, M1.frontM(huge))
    env2 = [X.tget(O, regs1, r) for r in M1.outsM(huge)[:24]]
    if n is None:
        n = n_split(prog)
    regs2, f2 = X.akvalues(O, env2, prog[:n])
    need = need_regs(prog, n, hull_regs)
    return dict(n=n, need=need, sp=sparse(regs2, need), f1=f1, f2=f2, regs2=regs2)
