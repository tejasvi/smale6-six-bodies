"""The Lean text of one certificate: the numbers packed into one natural number for each list (R1FC.Pack), the definitions and the theorems of one class at one box."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import re
import class_certificate as c1
import cluster_certificate as cc
from cluster_certificate import H49, S3C, S3H

CLS = ['11', '1w', 'w1', 'ww', 'ww2']
AB = {'11': ('cOne', 'cOne'), '1w': ('cOne', 'cOm'), 'w1': ('cOm', 'cOne'), 'ww': ('cOm', 'cOm'), 'ww2': ('cOm', 'cOm2')}


def li(xs):
    return '[' + ', '.join('(%d)' % x for x in xs) + ']'


def lli(rows):
    return '[' + ', '.join(li(r) for r in rows) + ']'


def kill_lean(k):
    return '.g (%d) (%d)' % (k[1], k[2]) if k[0] == 'g' else '.r %d %d' % (k[1], k[2])


def pack_nat(vals):
    P, s = 0, 0
    for v in vals:
        assert v >= 0
        L = v.bit_length()
        assert L < 65536
        P |= (L << s) | (v << (s + 16))
        s += 16 + L
    return P


def zzenc(x):
    return 2 * x if x >= 0 else -2 * x - 1


def pI(xs):
    return '(unpackI %d 0x%x)' % (len(xs), pack_nat([zzenc(x) for x in xs]))


def pRows(rows):
    k = len(rows[0]) if rows else 0
    if rows and all(len(r) == k for r in rows):
        flat = [x for r in rows for x in r]
        return '(chunkL %d %d (unpackI %d 0x%x))' % (k, len(rows), len(flat), pack_nat([zzenc(x) for x in flat]))
    return lli(rows)


def rec_packed(D):
    return ('{ cR := %s, cI := %s,\n    V := %s,\n    rR := %s, rI := %s,\n    Y := %s,\n    Z := %s,\n    jn := %d, kill := %s }' %
            (pI(D['cR']), pI(D['cI']), pRows([row[:4] for row in D['V']]), pI(D['rR']), pI(D['rI']), pRows(D['Y']),
             pRows(D['Z']), D['jn'], kill_lean(D['kill'])))


def clrec_packed(D):
    return ('{ j0 := %d, cR := %s, cI := %s,\n    V := %s,\n    rR := %s, rI := %s,\n    Y := %s,\n    Z := %s,\n    E := %d, jn := %d, kill := %s }' %
            (D['j0'], pI(D['cR']), pI(D['cI']), pRows([row[:4] for row in D['V']]), pI(D['rR']), pI(D['rI']),
             pRows(D['Y']), pRows(D['Z']), D['E'], D['jn'], kill_lean(D['kill'])))


def cert_data(c, lo, hi, route):
    pc = [(lo[t] + hi[t]) * H49 for t in range(3)] + [S3C]
    h = [(hi[t] - lo[t]) * H49 + 1 for t in range(3)] + [S3H]
    if route == 'reg':
        info, Ds = c1.build_class(c, pc, h, verbose=False)
        if not info['ok']:
            raise RuntimeError('regenerated regular certificate fails: class %s box %s %s' % (c, lo, hi))
        return ('reg', Ds, None)
    ci, Dregs, Dcl = cc.class_cluster(c, pc, h)
    if not ci['ok']:
        raise RuntimeError('regenerated cluster certificate fails: box %s %s' % (lo, hi))
    return ('cl', Dregs, Dcl)


def box_lean(lo, hi):
    return '⟨(%d), (%d), (%d), (%d), (%d), (%d)⟩' % (lo[0], lo[1], lo[2], hi[0], hi[1], hi[2])


def class_text(k, c, data):
    A, B = AB[c]
    ci = CLS.index(c)
    route, Ds, Dcl = data
    p = 'n%d_%s' % (k, c)
    L = []
    for i, D in enumerate(Ds):
        L.append('noncomputable def %s_r%d : Rec :=\n  %s' % (p, i, rec_packed(D)))
    L.append('noncomputable def %s_rs : List Rec := [%s]' % (p, ', '.join('%s_r%d' % (p, i) for i in range(len(Ds)))))
    if route == 'cl':
        L.append('noncomputable def %s_cb : ClRec :=\n  %s' % (p, clrec_packed(Dcl)))
        L.append('noncomputable def %s_cl : ClRec2 := ⟨%s_cb, (%d), (%d)⟩' % (p, p, Dcl['gR'], Dcl['gI']))
        L.append('noncomputable def %s_cc : CC := .cl %s_rs %s_cl' % (p, p, p))
    else:
        L.append('noncomputable def %s_cc : CC := .reg %s_rs' % (p, p))
    pcb, hb = '(pcOf B%d)' % k, '(hOf B%d)' % k
    for i in range(len(Ds)):
        L.append('theorem %s_ok%d : recOK %s %s %s %s %s_r%d = true := by decide +kernel' % (p, i, A, B, pcb, hb, p, i))
        if route == 'cl':
            L.append('theorem %s_dc%d : (recD %s %s %s %s %s_r%d).disjA (recDC %s %s %s %s %s_cl.base) = true := by decide +kernel' %
                     (p, i, A, B, pcb, hb, p, i, A, B, pcb, hb, p))
    L.append('theorem %s_pairs : pairsOK %s %s %s %s %s_rs = true := by decide +kernel' % (p, A, B, pcb, hb, p))
    need = 13 if route == 'cl' else (14 if c == 'ww2' else 15)
    if len(Ds) != need:
        raise RuntimeError('record count %d != %d (class %s route %s)' % (len(Ds), need, c, route))
    L.append('theorem %s_len : %d ≤ %s_rs.length := by decide' % (p, need, p))
    oks = ', '.join('%s_ok%d' % (p, i) for i in range(len(Ds)))
    if route == 'cl':
        L.append('theorem %s_okcl : clOK2 %s %s %s %s %s_cl = true := by decide +kernel' % (p, A, B, pcb, hb, p))
        dcs = ', '.join('%s_dc%d' % (p, i) for i in range(len(Ds)))
        L.append('theorem %s_cls : classOK %d %s %s %s_cc = true := by' % (p, ci, pcb, hb, p))
        L.append('  show ccOK %s %s %s %s (.cl %s_rs %s_cl) = true' % (A, B, pcb, hb, p, p))
        L.append('  rw [ccOK, certOKCl2, certOK, %s_pairs, %s_okcl, decide_eq_true %s_len]' % (p, p, p))
        L.append('  simp only [%s_rs, List.all_cons, List.all_nil, %s, %s, Bool.and_true, Bool.true_and]' % (p, oks, dcs))
    elif c == 'ww2':
        L.append('theorem %s_cls : classOK %d %s %s %s_cc = true := by' % (p, ci, pcb, hb, p))
        L.append('  show (certOK %s %s %s %s %s_rs && decide (14 ≤ %s_rs.length)) = true' % (A, B, pcb, hb, p, p))
        L.append('  rw [certOK, %s_pairs, decide_eq_true %s_len]' % (p, p))
        L.append('  simp only [%s_rs, List.all_cons, List.all_nil, %s, Bool.and_true, Bool.true_and]' % (p, oks))
    else:
        L.append('theorem %s_cls : classOK %d %s %s %s_cc = true := by' % (p, ci, pcb, hb, p))
        L.append('  show ccOK %s %s %s %s (.reg %s_rs) = true' % (A, B, pcb, hb, p))
        L.append('  rw [ccOK, certOK, %s_pairs, decide_eq_true %s_len]' % (p, p))
        L.append('  simp only [%s_rs, List.all_cons, List.all_nil, %s, Bool.and_true, Bool.true_and]' % (p, oks))
    return L


def fast_form(t):
    """the later form of a certificate file: one kernel test for all records of a class (R1PC.Fast) and one for its pair (R1PC.K8); data, names and statements stay"""
    o = []; n = 0
    for l in t.splitlines():
        if re.match(r'^theorem \w+_ok\d+ : recOK ', l): continue
        m = re.match(r'^theorem (\w+)_pairs : pairsOK (.*) (\w+_rs) = true := by decide \+kernel$', l)
        if m:
            p, a, r = m.groups(); assert r == p + '_rs'; n += 1
            o += ['theorem %s_cn : certF %s %s = true := by decide +kernel' % (p, a, r), 'theorem %s_cert : certOK %s %s = true := certOK_of_nat %s_cn' % (p, a, r, p)]; continue
        m = re.match(r'^  rw \[(ccOK, )?certOK, (\w+)_pairs, decide_eq_true \w+_len\]$', l)
        if m: o.append('  rw [%s%s_cert, decide_eq_true %s_len] <;> rfl' % (m.group(1) or '', m.group(2), m.group(2))); continue
        m = re.match(r'^  rw \[(ccOK, )?certOKCl2, certOK, (\w+)_pairs, (.*)\]$', l)
        if m: o.append('  rw [%scertOKCl2, %s_cert, %s]' % (m.group(1) or '', m.group(2), m.group(3))); continue
        m = re.match(r'^  simp only \[(\w+)_rs, List.all_cons, List.all_nil, (.*), Bool.and_true, Bool.true_and\]$', l)
        if m:
            k = [x for x in m.group(2).split(', ') if not re.match(r'^\w+_ok\d+$', x)]
            if not k: continue
            o.append('  simp only [%s_rs, List.all_cons, List.all_nil, %s, Bool.and_true, Bool.true_and]' % (m.group(1), ', '.join(k))); continue
        m = re.match(r'^theorem (\w+)_okcl : clOK2 (.*) = true := by decide \+kernel$', l)
        if m: o += ['theorem %s_clf : clF %s = true := by decide +kernel' % m.groups(), 'theorem %s_okcl : clOK2 %s = true := clOK2_of_nat %s_clf' % (m.group(1), m.group(2), m.group(1))]; continue
        if l == 'import R1FC.Pack': o += [l, 'import R1PC.K8']; continue
        if l.startswith('open ') and 'R1FC.Pack' in l: l += ' R1PC.Fast R1PC.K8'
        o.append(l)
    s = '\n'.join(o) + '\n'; assert 'recOK ' not in s and '_pairs' not in s and n == len(re.findall(r'_cert : ', s)); return s
