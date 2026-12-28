import json
import os
import sys
import time

nn = lambda v: '(nat_lit %d)' % v
HEAD = ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '']
KL, KH = J['kl'], J['kh']
B = ('false', 'true')
ns = 'MMA.%s' % a.tag
SZ = {}

def size(t):
    if id(t) not in SZ:
        SZ[id(t)] = 1 + (sum(size(k) for k in t[3]) if t[0][:4] == 'node' or t[0] == 'win' else 0)
    return SZ[id(t)]

CUTS = set()

def plan_cut(t):

    kids = t[3] if t[0][:4] == 'node' or t[0] == 'win' else []
    c = [plan_cut(k) for k in kids]
    while 1 + sum(c) > a.lim:
        js = [j for j, k in enumerate(kids) if c[j] > 1 and id(k) not in CUTS]
        if not js:
            break
        j = max(js, key=lambda j: c[j])
        CUTS.add(id(kids[j]))
        c[j] = 1
    return 1 + sum(c)

CUTS |= MARKS
is_cut = lambda t: id(t) in CUTS if a.lim else (t[0][:4] == 'node' or (WIN and t[0] == 'win')) and a.cutmin <= size(t) <= a.cut
subs, HYPS = [], []

KND = 'MMExt.Kind.%s' % (J.get('kind') or 'y0')
has_sp = lambda t: t[0] in ('leaf', 'nodeA', 'nodeM') and (any(e.sp for e in t[2]) or (t[0] != 'leaf' and any(has_sp(k) for k in t[3])))

def consE(X):
    s = 'MmApx.AllOKE.nil'
    for e in reversed(X):
        s = ('MmApx.AllOKE.consX n%d.%s_ok (%s)' if e.sp else 'MmApx.AllOKE.cons n%d.%s_ok (by decide +kernel) (%s)') % (e.nid, e.n, s)
    return s

def cons(X, base='.nil'):
    s = base
    for e in reversed(X):
        s = '.cons %s (%s)' % ('n%d.%s_ok' % (e.nid, e.n), s) if s != base or base != '.nil' else '.cons %s .nil' % ('n%d.%s_ok' % (e.nid, e.n))
    return s

lst = lambda X: '[%s]' % ', '.join('n%d.%s' % (e.nid, e.n) for e in X)

class Mod:
    def __init__(s, name):
        s.name, s.L, s.imp, s.k, s.E = name, [], set(), 0, False

    def okline(s, p, rest):

        if s.E:
            return 'theorem t%s_ok : MmApx.OKsE %s G %s %s C0 %s t%s c%s := MmApx.OKsE%s' % (p, KND, nn(KL), nn(KH), nn(RG), p, p, rest)
        return 'theorem t%s_ok : t%s.OKs G %s %s C0 %s c%s := %s' % (p, p, nn(KL), nn(KH), nn(RG), p, rest)

    def node(s, t, cx, path, top):

        k = s.k
        s.k += 1
        p = '%s%d' % (s.pre, k)
        s.L.append('noncomputable def c%s : MmApl.ACel := %s' % (p, cx))
        kind = t[0]
        if (a.lim or s.name == 'T') and not top and is_cut(t):
            q = subtree(t, path)
            s.imp.add('MMA_%s_%s' % (a.tag, q))
            s.L += ['noncomputable def t%s : MmApl.ATree := .ext' % p, s.okline(p, '.extE (d := c%s_0) @%s_sq (by decide +kernel)' % (q, q)) if s.E else 'theorem t%s_ok : t%s.OKs G %s %s C0 %s c%s := @MmApl.ATree.OKs.extE _ _ _ _ _ c%s_0 c%s @%s_sq (by decide +kernel)' % (p, p, nn(KL), nn(KH), nn(RG), p, q, p, q)]
            return p
        if kind == 'cut':
            s.L += ['noncomputable def t%s : MmApl.ATree := .cut' % p, s.okline(p, '.cut')]
            return p
        if kind == 'nor':
            s.L += ['noncomputable def t%s : MmApl.ATree := .nor %s' % (p, t[2]), s.okline(p, '.nor')]
            return p
        if kind == 'ext':
            HYPS.append(t[2])
            s.L += ['noncomputable def t%s : MmApl.ATree := .ext' % p, 'axiom hyp_%s : MmApl.SqC G %s %s C0 %s c%s' % (t[2], nn(KL), nn(KH), nn(RG), p),
                    'theorem t%s_ok : t%s.OKs G %s %s C0 %s c%s := @MmApl.ATree.OKs.ext _ _ _ _ _ _ @hyp_%s' % (p, p, nn(KL), nn(KH), nn(RG), p, t[2])]
            return p
        X = t[2]
        s.imp |= {e.mod for e in X}
        if kind == 'leaf':
            s.L += ['noncomputable def t%s : MmApl.ATree := .leaf %s' % (p, lst(X)), s.okline(p, '.leaf (%s)' % (consE if s.E else cons)(X))]
            return p
        f = 'qA' if kind == 'nodeA' else 'qM G'
        ks = [s.node(kt, 'MmApl.%s c%s %s %s' % (f, p, B[b1], B[b2]), X + path, False) for kt, (b1, b2) in zip(t[3], BITS)]
        s.L += ['noncomputable def t%s : MmApl.ATree := .%s %s %s' % (p, kind, lst(X), ' '.join('t' + q for q in ks)),
                s.okline(p, '.%s (%s) %s' % (kind, (consE if s.E else cons)(X), ' '.join('t%s_ok' % q for q in ks)))]
        return p

def consW(X):
    s = 'MmApx.AllOKE.nil'
    for e in reversed(X):
        s = 'MmApx.AllOKE.%s n%d.%s_ok (by decide +kernel) (%s)' % ('consXW' if e.sp else 'consW', e.nid, e.n, s)
    return s

wtxt = lambda w: '%s ⟨%s⟩' % (w['w'], ', '.join(nn(v) for v in w['n']))

def HN(x):

    return x if not HOLE else x.replace('MmApx.OKsW MM', 'MmApx.OKsN SG MM').replace('MmApx.OKsW.', 'MmApx.OKsN.').replace('MmApx.SqT G', 'MmApx.SqN SG G').replace('MmApx.sqT_of_chk0W', 'MmApx.sqN_of_chk0N')

class ModW(Mod):

    def line(s, p, kw, rest):
        return HN('theorem t%s_ok : MmApx.OKsW %s G C0 %s t%s %s %s c%s := %s' % (p, KND, nn(RG), p, nn(kw[0]), nn(kw[1]), p, rest))

    def node(s, t, cx, path, top, kw=None):
        k = s.k
        s.k += 1
        p = '%s%d' % (s.pre, k)
        d = lambda x: 'noncomputable def t%s : MmApx.WTree := %s' % (p, x)
        s.L.append('noncomputable def c%s : MmApl.ACel := %s' % (p, cx))
        kind = t[0]
        if (a.lim or s.name == 'T') and not top and is_cut(t):
            q = subtree(t, path, kw)
            s.imp.add('MMA_%s_%s' % (a.tag, q))
            s.L += [d('.ext'), s.line(p, kw, 'MmApx.OKsW.extE (d := c%s_0) %s_sq (by decide +kernel)' % (q, q))]
        elif kind == 'cut':
            s.L += [d('.cut'), s.line(p, kw, 'MmApx.OKsW.cut')]
        elif kind == 'nor':
            s.L += [d('.nor %s' % t[2]), s.line(p, kw, 'MmApx.OKsW.nor')]
        elif kind == 'pol':
            s.pol = True
            s.L += [d('.ext'), s.line(p, kw, 'MmApx.OKsN.pol (d := %s) (al := %s) (ah := %s) (mu := %s) (r := %s) (by decide +kernel)' % tuple(nn(v) for v in t[2]))]
        elif kind == 'outr':
            s.outr = True
            s.L += [d('.ext'), s.line(p, kw, 'MmApx.OKsW.outR (h := %s) (by decide +kernel)' % t[2])]
        elif kind == 'core':
            s.L += [d('.ext'), s.line(p, kw, 'MmApx.OKsN.core (l := %s) (w := (%s)) (by decide +kernel)' % (nn(t[2]), ', '.join(nn(v) for v in J.get('holew', (0, 0, 0)))))]
        elif kind == 'out':
            s.L += [d('.out %s' % wtxt(t[2])), s.line(p, kw, 'MmApx.OKsW.out')]
        elif kind == 'ext':
            HYPS.append(t[2])
            s.L += [d('.ext'), HN('axiom hyp_%s : MmApx.SqT G %s %s C0 %s c%s' % (t[2], nn(kw[0]), nn(kw[1]), nn(RG), p)), s.line(p, kw, 'hyp_%s' % t[2])]
        elif kind == 'win':
            q = s.node(t[3][0], 'c%s' % p, path, False, t[4])
            s.L += [d('.win %s t%s' % (wtxt(t[2]), q)), s.line(p, kw, 'MmApx.OKsW.win t%s_ok (by decide +kernel)' % q)]
        else:
            X = t[2]
            s.imp |= {e.mod for e in X}
            if kind == 'leaf':
                s.L += [d('.leaf %s' % lst(X)), s.line(p, kw, 'MmApx.OKsW.leaf (%s)' % consW(X))]
            else:
                f = 'qA' if kind == 'nodeA' else 'qM G'
                ks = [s.node(kt, 'MmApl.%s c%s %s %s' % (f, p, B[b1], B[b2]), X + path, False, kw) for kt, (b1, b2) in zip(t[3], BITS)]
                s.L += [d('.%s %s %s' % (kind, lst(X), ' '.join('t' + q for q in ks))), s.line(p, kw, 'MmApx.OKsW.%s (%s) %s' % (kind, consW(X), ' '.join('t%s_ok' % q for q in ks)))]
        return p

WR = []
ATI = dict(zip(('m1c', 'm2c', 'hq', 'acr', 'aci', 'raq', 'g1r', 'g1i', 'g2r', 'g2i', 'Tlo', 'Thi'), (C0[0], C0[1], C0[2], C0[3] >> 30, C0[4] >> 30, RG, G1[0], G1[1], G2[0], G2[1], J['T'][0], J['T'][1])))

def top_sp(t):

    if t[0] == 'leaf':
        return any(e.sp for e in t[2])
    if t[0][:4] != 'node':
        return False
    return any(e.sp for e in t[2]) or any(top_sp(k) for k in t[3] if not is_cut(k))

def emit(m, t, cx, path, top, kw=None):
    m.imp |= {e.mod for e in path}
    if WIN:
        p = m.node(t, cx, path, True, kw)
        k2 = '%s %s' % (nn(kw[0]), nn(kw[1]))
        m.L += ['noncomputable def %s_A : List MmApl.El := %s' % (m.name, lst(path)), '',
                'theorem %s_chk : MmApx.chk0W G C0 %s t%s %s c%s %s_A = true := by decide +kernel' % (m.name, nn(RG), p, k2, p, m.name), '',
                '/-- the square is closed -/', HN('theorem %s_sq : MmApx.SqT G %s C0 %s c%s := MmApx.sqT_of_chk0W (κ := %s) (A := %s_A) %s_chk (%s) t%s_ok' % (m.name, k2, nn(RG), p, KND, m.name, m.name, consW(path), p)), '']
        return finish(m, t, top)
    m.E = any(e.sp for e in path) or (has_sp(t) if not top else top_sp(t))
    p = m.node(t, cx, path, True)
    m.L += ['noncomputable def %s_A : List MmApl.El := %s' % (m.name, lst(path)), '',
            'theorem %s_chk : MmApl.chk0 G C0 %s t%s c%s %s_A = true := by decide +kernel' % (m.name, nn(RG), p, p, m.name), '',
            '/-- the square is closed -/', 'theorem %s_sq : MmApl.SqC G %s %s C0 %s c%s := %s (A := %s_A) %s_chk (%s) t%s_ok' % (m.name, nn(KL), nn(KH), nn(RG), p, 'MmApx.sqC_of_chk0E (κ := %s)' % KND if m.E else 'MmApl.sqC_of_chk0', m.name, m.name, (consE if m.E else cons)(path), p), '']
    return finish(m, t, top)

def finish(m, t, top):
    if top:
        Tl, Th = J['T']
        m.L += ['/-- **the disc around the double root of the box %+d%+d is closed**: |a - cen(m)| <= %d / 2^30, T in [%d, %d] / 2^30, whole mass box -/' % (J['box'][0], J['box'][1], RG, Tl, Th),
                'theorem closed%s : MmGlue1.Closed (MmApl.tileA G C0 %s %s %s) := %s (thq := %s) (tlq := %s) %s_sq (by decide +kernel)' % (' (hS : MmGlue1.SClosed SG)' if HOLE else '', nn(RG), nn(Tl), nn(Th), 'MmApx.closed_discN hS' if HOLE else ('MmApx.closed_discT' if WIN else 'MmApl.closed_disc'), nn(J['thq']), nn(J['tlq']), m.name), '']
        zz = lambda v: '(%d)' % v if v < 0 else '%d' % v
        m.L += ['/-- the same tile as twelve integers -/', 'def tile : MmGlue1.ATile := ⟨%s⟩' % ', '.join(zz(v) for v in ATI.values()), '',
                'theorem tile_eq : MmApl.tileA G C0 %s %s %s = tile := rfl' % (nn(RG), nn(Tl), nn(Th)), '', 'theorem tile_closed%s : MmGlue1.Closed tile := tile_eq ▸ closed%s' % ((' (hS : MmGlue1.SClosed SG)', ' hS') if HOLE else ('', '')), '']
    txt = '\n'.join((['import MmApx.CorAV1M'] if HOLE else (['import MmApx.WinAV1M'] if WIN else ['import MmApl.ExtAV2'])) + ['import PTMF3Leaf_Pack6_v2'] + (['import MmApx.SpcAV1M'] if m.E else []) + (['import MmApx.PolAV1M'] if getattr(m, 'pol', False) else []) + (['import MmApx.OutRV1M'] if getattr(m, 'outr', False) else []) + ['import %s' % q for q in sorted(set(m.imp) | {'MMA_%s_G' % a.tag})] + HEAD + ['namespace %s' % ns, '', 'open PTMF3Leaf', ''] + m.L + ['end %s' % ns, '', '#print axioms %s.%s' % (ns, 'tile_closed' if top else m.name + '_sq'), ''])
    with open(os.path.join(a.outdir, 'MMA_%s_%s.lean' % (a.tag, m.name)), 'w') as f:
        f.write(txt)
    WR.append((m.name, len(txt), size(t)))

def subtree(t, path, kw=None):
    q = 'S%d' % len(subs)
    subs.append(q)
    m = (ModW if WIN else Mod)(q)
    m.pre = q + '_'
    c = t[1]
    zi = lambda v: '(Int.ofNat (nat_lit %d))' % v if v >= 0 else '(Int.negSucc (nat_lit %d))' % (-v - 1)
    emit(m, t, '⟨%s, %s, %s, %s, %s, %s⟩' % (zi(c[0]), zi(c[1]), nn(c[2]), zi(c[3]), zi(c[4]), nn(c[5])), path, False, kw)
    return q

top = (ModW if WIN else Mod)('T')
top.pre = 'T_'
emit(top, T, 'C0', [], True, (KL, KH))
