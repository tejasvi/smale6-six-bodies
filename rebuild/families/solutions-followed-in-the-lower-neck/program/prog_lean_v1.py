"""prog_lean_v1"""
def I(x): return '(Int.ofNat (%s))' % N(x) if x >= 0 else '(Int.negSucc (%s))' % N(-x - 1)
def N(x): return 'nat_lit %d' % x if x < 1 << 60 else 'nat_lit 0x%x' % x
def node(nd):
    t = nd[0]
    if t in ('fv', 'pv', 'bv'): return '.%s %d' % (t, nd[1])
    if t == 'cst': return '.cst %s %s' % (I(nd[1]), I(nd[2]))
    if t in ('add', 'sub', 'mul', 'rcp'): return '.%s %d %d' % (t, nd[1], nd[2])
    if t in ('neg', 'norm'): return '.%s %d' % (t, nd[1])
    if t == 'smul': return '.smul %s %d' % (I(nd[1]), nd[2])
    raise ValueError(nd)
def prog(name, P): return 'noncomputable def %s : List Node := [%s]' % (name, ', '.join(node(n) for n in P))
def nats(name, L): return 'noncomputable def %s : List Nat := [%s]' % (name, ', '.join(str(x) for x in L))
