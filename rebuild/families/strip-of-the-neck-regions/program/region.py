"""write the Lean files of one region"""
import ast
import math
import os
import re
import sys

LAY = 'NECK1.LAY_n3d9sc96s256'
KMOD = 'NECK1.P1.Kinds9V5'
SC = 96

def boxokb1(cs, hs):

    if len(cs) < 3:
        return False
    T = 2 ** 96
    c = lambda k: cs[k] if k < len(cs) else 0
    h = lambda k: hs[k] if k < len(hs) else 0
    return c(0) + h(0) <= 2 * T and 8 * (c(1) + h(1)) <= T and -T <= c(2) - h(2) and c(2) + h(2) <= T
NKEY = 47
NKEYU = 89
BLOCK_TAG = {'E': 0, 'H1': 1, 'W2': 2, 'C5hp': 3, 'C5hm': 4, 'C5rp': 5, 'C5rm': 6}

def kcU(T, j):

    if T in (5, 6):
        return {0: 2, 1: 3, 2: 6, 3: 7}.get(j)
    return j + 2 if j < 6 else None
HDR = ['', 'set_option autoImplicit false', 'set_option linter.all false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 4000000', '']

PACKN = os.environ.get('PACKN') == '1'
PACKPK = os.environ.get('PACKPK') == '1'
NPACK = {}
IMPMAP = {}
PKMODS = []

def is_ntep_h(l):

    return 'reNegS' in str(l.get('atoms', ''))

def atoms_lean_h(NC, at):

    k = [i for i, x in enumerate(at) if x[0] == 'reNegS']
    if not k:
        return NC.atoms_lean(at)
    assert k == list(range(len(at) - len(k), len(at))), ('reNegS not last', at)
    a = NC.atoms_lean(at[:len(at) - len(k)])
    return a[:-1] + ', ' + ', '.join('.reNegS (.out %d)' % at[i][1] for i in k) + ']'

W2RKINDS = ''

def is_w2r(l):

    if l.get('chart') != 'W2':
        return False
    best = ('', '')
    for part in W2RKINDS.split(','):
        if ':' in part:
            k, v = part.split(':')
            if l['mod'].startswith(k.strip()) and len(k.strip()) > len(best[0]):
                best = (k.strip(), v.strip())
    return best[1] == 'KD8W2.KindsW2RV1'

def is_ntep_b(l):

    return l.get('chart') == 'NTep' and 'ltQ' in str(l.get('atoms', ''))

def parse_atoms_h(NC, a):

    if isinstance(a, list):
        extra = [('reNegS', int(str(x[1]).split()[-1].strip('()')) if not isinstance(x[1], int) else x[1], None) for x in a if x and x[0] == 'reNegS']
        return NC.parse_atoms([x for x in a if not (x and x[0] == 'reNegS')]) + extra
    extra = [('reNegS', int(m.group(1)), None) for m in re.finditer(r'\.reNegS\s*\(\.out\s+(\d+)\)', a)]
    return NC.parse_atoms(re.sub(r'\.reNegS\s*\(\.out\s+\d+\)', '', a)) + extra

def pk_pack_emit(sroot, RT, pkw, LAY):

    allm = NSPKG + '.%s.PK.PKAll' % RT
    heav = sorted(set(v[1] for v in pkw.values()))
    fmod = {h: NSPKG + '.%s.PK.PKF%d' % (RT, i) for i, h in enumerate(heav)}
    imps = list(dict.fromkeys([v[0] for _, v in sorted(pkw.items())] + ['PTMCore1.LayV1', 'NTCHART1.KindsNEV1']))
    L = ['import %s' % m for m in imps] + HDR + [
        '/-! # %s (dapT1b1b; generator v11r, PACKPK): the boxes of %d PK2 records (one section per box, as the v11m wrappers) -/' % (allm, len(pkw)), '']
    for wmod_, (pl_, ph_, pcs_, phs_) in sorted(pkw.items()):
        L += ['namespace %s' % wmod_, '', 'open PTM PTMCore1', '',
              'noncomputable abbrev CS : List Int := %s' % pcs_, 'noncomputable abbrev HS : List Nat := %s' % phs_, '',
              'theorem box_ok : boxB %s CS HS = true := by decide +kernel' % LAY, '', 'end %s' % wmod_, '']
        IMPMAP[wmod_] = allm
        IMPMAP[wmod_ + 'Facts'] = fmod[ph_]
    L += ['#print axioms %s.box_ok' % w_ for w_ in sorted(pkw)]
    p = os.path.join(sroot, *allm.split('.')) + '.lean'
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w') as f_:
        f_.write('\n'.join(L) + '\n')
    for h in heav:
        with open(os.path.join(sroot, *fmod[h].split('.')) + '.lean', 'w') as f_:
            f_.write('\n'.join(['import %s' % allm, 'import %s' % h] + HDR + [
                '/-! # %s (dapT1b1b; generator v11r, PACKPK): the record theorems of the PK2 module %s -/' % (fmod[h], h)]) + '\n')
    PKMODS[:] = [allm.replace('.', '/')] + [fmod[h].replace('.', '/') for h in heav]

PACKK = int(os.environ.get('PACKK') or 0)

def k_pack_post(sroot, runmods):

    if PACKK < 2:
        return runmods
    ks = [m for m in runmods if re.match(re.escape(NSPKG) + r'/[A-Za-z0-9_]+/Kk[0-9]+c[0-9]+$', m)]
    if not ks:
        return runmods
    rt_ = ks[0].split('/')[1]
    kmap, first = {}, {}
    for gi in range(0, len(ks), PACKK):
        grp = ks[gi:gi + PACKK]
        pm = NSPKG + '/%s/KP%d' % (rt_, gi // PACKK)
        names = set(x.replace('/', '.') for x in grp)
        imps, body = [], []
        for m in grp:
            lines = open(os.path.join(sroot, m + '.lean')).read().split('\n')
            k = 0
            while k < len(lines) and lines[k].startswith('import '):
                k += 1
            assert lines[k:k + len(HDR)] == HDR, ('K module header', m)
            for x in lines[:k]:
                assert x.split()[1] not in names, ('pack member imports a member', m, x)
            imps += lines[:k]
            body += lines[k + len(HDR):]
            kmap[m.replace('/', '.')] = pm.replace('/', '.')
        first[grp[0]] = pm
        with open(os.path.join(sroot, pm + '.lean'), 'w') as f_:
            f_.write('\n'.join(list(dict.fromkeys(imps)) + HDR + body) + '\n')
    new = []
    for m in runmods:
        if m in first:
            new.append(first[m])
        elif m.replace('/', '.') not in kmap:
            new.append(m)
    for m in new:
        p = os.path.join(sroot, m + '.lean')
        lines = open(p).read().split('\n')
        out, seen, chg = [], set(), False
        for x in lines:
            if x.startswith('import '):
                y = 'import ' + kmap.get(x.split()[1], x.split()[1])
                chg = chg or (y != x)
                if y in seen:
                    chg = True
                    continue
                seen.add(y)
                out.append(y)
            else:
                out.append(x)
        if chg:
            with open(p, 'w') as f_:
                f_.write('\n'.join(out))
    return new

PACKPKF = os.environ.get('PACKPKF') == '1'
PACKW = os.environ.get('PACKW') == '1'
PACKNG = int(os.environ.get('PACKNG') or 0)

def grp_pack(sroot, runmods, groups):

    pmap = {}
    for pm, mem in groups:
        if len(mem) < 2:
            continue
        names = [x.replace('/', '.') for x in mem]
        nset = set(names)
        heads, bodies, deps = {}, {}, {}
        for m, nmd in zip(mem, names):
            lines = open(os.path.join(sroot, m + '.lean')).read().split('\n')
            k = 0
            while k < len(lines) and lines[k].startswith('import '):
                k += 1
            assert lines[k:k + len(HDR)] == HDR, ('header', m)
            heads[nmd] = lines[:k]
            bodies[nmd] = lines[k + len(HDR):]
            deps[nmd] = [x.split()[1] for x in lines[:k] if x.split()[1] in nset]
        order, done = [], set()
        while len(order) < len(names):
            ready = [x for x in names if x not in done and all(d in done for d in deps[x])]
            assert ready, ('import cycle in pack', pm)
            for x in ready:
                order.append(x)
                done.add(x)
        imps, body = [], []
        for x in order:
            imps += [y for y in heads[x] if y.split()[1] not in nset]
            body += bodies[x]
        with open(os.path.join(sroot, pm + '.lean'), 'w') as f_:
            f_.write('\n'.join(list(dict.fromkeys(imps)) + HDR + body) + '\n')
        for x in names:
            pmap[x] = pm.replace('/', '.')
    if not pmap:
        return runmods
    new, placed = [], set()
    for m in runmods:
        nm_ = m.replace('/', '.')
        if nm_ in pmap:
            if pmap[nm_] not in placed:
                placed.add(pmap[nm_])
                new.append(pmap[nm_].replace('.', '/'))
        else:
            new.append(m)
    for m in new:
        p = os.path.join(sroot, m + '.lean')
        lines = open(p).read().split('\n')
        out, seen, chg = [], set(), False
        self_ = m.replace('/', '.')
        for x in lines:
            if x.startswith('import '):
                y = 'import ' + pmap.get(x.split()[1], x.split()[1])
                if y.split()[1] == self_:
                    chg = True
                    continue
                chg = chg or (y != x)
                if y in seen:
                    chg = True
                    continue
                seen.add(y)
                out.append(y)
            else:
                out.append(x)
        if chg:
            with open(p, 'w') as f_:
                f_.write('\n'.join(out))
    return new

def more_pack_post(sroot, runmods):

    groups = []
    if PACKPKF:
        pk = [m for m in runmods if re.match(re.escape(NSPKG) + r'/[A-Za-z0-9_]+/PK/PKF[0-9]+$', m)]
        if pk:
            groups.append((NSPKG + '/%s/PK/PKFA' % pk[0].split('/')[1], pk))
    if PACKW:
        ws = [m for m in runmods if re.match(re.escape(NSPKG) + r'/[A-Za-z0-9_]+/[REXTW]w[0-9]+c[0-9]+$', m)]
        if ws:
            groups.append((NSPKG + '/%s/WA' % ws[0].split('/')[1], ws))
    if PACKNG > 0:
        nc = [m for m in runmods if re.match(re.escape(NSPKG) + r'/[A-Za-z0-9_]+/NC[0-9]+$', m)]
        if nc:
            per = -(-len(nc) // PACKNG)
            for i in range(0, len(nc), per):
                groups.append((NSPKG + '/%s/NG%d' % (nc[0].split('/')[1], i // per), nc[i:i + per]))
    return grp_pack(sroot, runmods, groups) if groups else runmods

def pk_pack_post(sroot, runmods):

    if not PACKPK:
        return runmods
    new = list(PKMODS) + [m for m in runmods if m.replace('/', '.') not in IMPMAP]
    for m in new:
        p = os.path.join(sroot, m + '.lean')
        lines = open(p).read().split('\n')
        out, seen, chg = [], set(), False
        for x in lines:
            if x.startswith('import '):
                y = 'import ' + IMPMAP.get(x.split()[1], x.split()[1])
                chg = chg or (y != x)
                if y in seen:
                    chg = True
                    continue
                seen.add(y)
                out.append(y)
            else:
                out.append(x)
        if chg:
            with open(p, 'w') as f_:
                f_.write('\n'.join(out))
    return new
GROUP = {'O': 8, 'Oa': 8, 'S': 8, 'OH': 8, 'OaH': 8, 'HR': 7, 'OaNp': 7, 'OaNm': 7,
         'W2': 8, 'E': 8, 'H1': 8, 'C5hp': 8, 'C5hm': 8, 'C5rp': 8, 'C5rm': 8, 'PAIR': 8, 'HXG': 7, 'W0': 7, 'Ses': 8, 'NTep': 8, 'NSep': 8, 'Z4trp': 8, 'C5Lp': 8}
PINPOW = {'C5hp': 2, 'C5hm': 2, 'C5rp': 5, 'C5rm': 5}
CRN_CHARTS = {'W0', 'E', 'H1', 'C5hp', 'C5hm', 'C5rp', 'C5rm', 'HXG', 'Ses', 'NTep', 'NSep', 'Z4trp', 'C5Lp'}
ZK_CHARTS = {'E', 'C5hp', 'C5hm'}
W2KILL = 'LB3W.Crn.GlueW2V1'
TIGHTX = os.environ.get('NOTIGHTX') != '1'
NSPKG = os.environ.get('NSPKG') or 'UREC'
W2KILL3 = 'UREC.LNW2E.GlueW2E3'
Q96 = 1 << 96

def iroot_floor(n, r):
    if n <= 0:
        return 0
    lo, hi = 0, 1 << ((n.bit_length() + r - 1) // r + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** r <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo

def pin_e_box(lbox, pp):

    if pp == 1:
        return lbox
    glo, ghi = lbox[0][0] - lbox[1][0], lbox[0][0] + lbox[1][0]
    if glo < 0:
        glo = 0
    Qk = Q96 ** (pp - 1)

    elo = (glo ** pp + Qk - 1) // Qk

    ehi = (ghi ** pp) // Qk
    if elo > ehi:
        return None
    if (elo + ehi) % 2:
        if ehi > elo:
            ehi -= 1
        else:
            return None
    return ([(elo + ehi) // 2, lbox[0][1], lbox[0][2]], [(ehi - elo) // 2, lbox[1][1], lbox[1][2]])

def g_box_for_e_box(ebox, pp, lbox):

    if pp == 1:
        return ebox
    elo, ehi = ebox[0][0] - ebox[1][0], ebox[0][0] + ebox[1][0]
    g_leaf_lo, g_leaf_hi = lbox[0][0] - lbox[1][0], lbox[0][0] + lbox[1][0]
    Qk = Q96 ** (pp - 1)
    glo = iroot_floor(elo * Qk, pp)
    ghi = iroot_floor(ehi * Qk, pp)
    if ghi ** pp < ehi * Qk:
        ghi += 1
    if glo < g_leaf_lo or ghi > g_leaf_hi:
        raise SystemExit('g_box_for_e_box: ebox [%d,%d] escapes g-leaf [%d,%d] for pp=%d' % (elo, ehi, g_leaf_lo, g_leaf_hi, pp))
    if (glo + ghi) % 2:
        if glo > g_leaf_lo:
            glo -= 1
        elif ghi < g_leaf_hi:
            ghi += 1
        else:
            raise SystemExit('g_box_for_e_box: cannot fix parity inside leaf')
    return ([(glo + ghi) // 2, ebox[0][1], ebox[0][2]], [(ghi - glo) // 2, ebox[1][1], ebox[1][2]])

def g_box_pow(ebox, k):

    elo, ehi = ebox[0][0] - ebox[1][0], ebox[0][0] + ebox[1][0]
    Qk = Q96 ** (k - 1)
    glo = iroot_floor(elo * Qk, k)
    ghi = iroot_floor(ehi * Qk, k)
    if ghi ** k < ehi * Qk:
        ghi += 1
    if (glo + ghi) % 2:
        if glo > 0:
            glo -= 1
        else:
            ghi += 1
    return ([(glo + ghi) // 2, ebox[0][1], ebox[0][2]], [(ghi - glo) // 2, ebox[1][1], ebox[1][2]])

def icbrt_floor(n):

    if n <= 0:
        return 0
    x = 1 << ((n.bit_length() + 2) // 3 + 1)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            break
        x = y
    while x ** 3 > n:
        x -= 1
    while (x + 1) ** 3 <= n:
        x += 1
    return x

def i12root_floor(n):

    return iroot_floor(n, 12)

NT_SHIFT = 11 * 96

def boxNTInB_py(ce, he, cs, hs):

    if len(ce) != 3 or len(cs) != 3:
        return False
    eLo, eHi = ce[0] - he[0], ce[0] + he[0]
    lLo, lHi = ce[1] - he[1], ce[1] + he[1]
    sLo, sHi = cs[1] - hs[1], cs[1] + hs[1]
    return (0 <= eLo and 0 <= lLo and 0 <= sLo and sLo ** 12 * eHi ** 2 <= lLo ** 3 * 2 ** NT_SHIFT and
            lHi ** 3 * 2 ** NT_SHIFT <= sHi ** 12 * eLo ** 2 and cs[0] - hs[0] <= eLo and eHi <= cs[0] + hs[0] and
            cs[2] - hs[2] <= ce[2] - he[2] and ce[2] + he[2] <= cs[2] + hs[2])

SC96 = 96

def boxTRInB_py(ce, he, cs, hs):

    if len(ce) != 3 or len(cs) != 3:
        return False
    eLo, eHi = ce[0] - he[0], ce[0] + he[0]
    lLo, lHi = ce[1] - he[1], ce[1] + he[1]
    tLo, tHi = cs[0] - hs[0], cs[0] + hs[0]
    rLo, rHi = cs[1] - hs[1], cs[1] + hs[1]
    return (0 <= eLo and 0 <= lLo and 0 <= tLo and 0 <= rLo and rLo ** 2 * 2 ** SC96 <= lLo ** 3 and
            lHi ** 3 <= rHi ** 2 * 2 ** SC96 and tLo ** 2 * lHi ** 3 <= eLo ** 2 * 2 ** (3 * SC96) and
            eHi ** 2 * 2 ** (3 * SC96) <= tHi ** 2 * lLo ** 3 and
            cs[2] - hs[2] <= ce[2] - he[2] and ce[2] + he[2] <= cs[2] + hs[2])

def _isqrt_ceil(n):
    r = int(math.isqrt(n))
    return r if r * r >= n else r + 1

def tr_rect_boxes(trb, region, ratio=1.25):

    ta, tb = trb[0][0] - trb[1][0], trb[0][0] + trb[1][0]
    ra, rb = trb[0][1] - trb[1][1], trb[0][1] + trb[1][1]
    va, vb = trb[0][2] - trb[1][2], trb[0][2] + trb[1][2]
    re_lo, re_hi = region[0][0] - region[1][0], region[0][0] + region[1][0]
    rl_lo, rl_hi = region[0][1] - region[1][1], region[0][1] + region[1][1]
    rv_lo, rv_hi = region[0][2] - region[1][2], region[0][2] + region[1][2]
    v_lo, v_hi = max(va, rv_lo), min(vb, rv_hi)
    if v_lo >= v_hi or ra < 0 or ta < 0:
        return []
    s_lo = icbrt_floor(ra ** 2 * 2 ** SC96)
    while s_lo ** 3 < ra ** 2 * 2 ** SC96:
        s_lo += 1
    s_hi = icbrt_floor(rb ** 2 * 2 ** SC96)
    s_lo, s_hi = max(s_lo, rl_lo, 1), min(s_hi, rl_hi)
    out = []
    l1 = s_lo
    while l1 < s_hi:
        l2 = min(s_hi, int(l1 * ratio) + 1)

        e1 = _isqrt_ceil(-(-(ta ** 2 * l2 ** 3) // 2 ** (3 * SC96))) if ta > 0 else 0
        e2 = int(math.isqrt(tb ** 2 * l1 ** 3 // 2 ** (3 * SC96)))
        e1, e2 = max(e1, re_lo, 1), min(e2, re_hi)
        if e1 < e2:
            box = [[e1, e2], [l1, l2], [v_lo, v_hi]]
            for k in range(3):
                if (box[k][0] + box[k][1]) % 2:
                    box[k][1] -= 1
            if all(box[k][0] < box[k][1] for k in range(3)):
                cs = [(box[k][0] + box[k][1]) // 2 for k in range(3)]
                hs = [(box[k][1] - box[k][0]) // 2 for k in range(3)]
                if boxTRInB_py(cs, hs, trb[0], trb[1]):
                    out.append((cs, hs))
        l1 = l2
    return out

def tr_gbox(lnbox, trb):

    ce, he = lnbox
    eLo, eHi = ce[0] - he[0], ce[0] + he[0]
    lLo, lHi = ce[1] - he[1], ce[1] + he[1]

    r_lo = int(math.isqrt(lLo ** 3 // 2 ** SC96))
    while r_lo > 0 and r_lo ** 2 * 2 ** SC96 > lLo ** 3:
        r_lo -= 1
    r_hi = int(math.isqrt(lHi ** 3 // 2 ** SC96)) + 1
    while lHi ** 3 > r_hi ** 2 * 2 ** SC96:
        r_hi += 1
    t_lo = int(math.isqrt(eLo ** 2 * 2 ** (3 * SC96) // max(lHi ** 3, 1)))
    while t_lo > 0 and t_lo ** 2 * lHi ** 3 > eLo ** 2 * 2 ** (3 * SC96):
        t_lo -= 1
    t_hi = int(math.isqrt(eHi ** 2 * 2 ** (3 * SC96) // max(lLo ** 3, 1))) + 1
    while eHi ** 2 * 2 ** (3 * SC96) > t_hi ** 2 * lLo ** 3:
        t_hi += 1
    ta, tb = trb[0][0] - trb[1][0], trb[0][0] + trb[1][0]
    ra, rb = trb[0][1] - trb[1][1], trb[0][1] + trb[1][1]
    lims = [(max(t_lo, ta), min(t_hi, tb), ta, tb), (max(r_lo, ra), min(r_hi, rb), ra, rb)]
    cc, hh = [], []
    for lo, hi, fa, fb in lims:
        if (lo + hi) % 2:
            if hi < fb:
                hi += 1
            elif lo > fa:
                lo -= 1
            else:
                raise SystemExit('tr_gbox: cannot fix parity inside the TR leaf box')
        cc.append((lo + hi) // 2)
        hh.append((hi - lo) // 2)
    gb = ([cc[0], cc[1], ce[2]], [hh[0], hh[1], he[2]])
    assert boxTRInB_py(ce, he, gb[0], gb[1]), ('tr_gbox: transport check fails', lnbox, gb)
    return gb

def boxLNofTRB_py(cr, hr, ct, ht, cl, hl):

    if not (len(cr) == 3 and len(ct) == 3 and len(cl) == 3 and 0 <= ct[0] - ht[0] and 0 <= ct[1] - ht[1]):
        return False
    S = 2 ** SC96
    e1 = (cl[0] - hl[0] <= cr[0] - hr[0]) or ((cl[0] - hl[0]) * S <= (ct[0] - ht[0]) * (ct[1] - ht[1]))
    e2 = (cr[0] + hr[0] <= cl[0] + hl[0]) or ((ct[0] + ht[0]) * (ct[1] + ht[1]) <= (cl[0] + hl[0]) * S)
    l1 = (cl[1] - hl[1] <= cr[1] - hr[1]) or ((cl[1] - hl[1]) ** 3 <= (ct[1] - ht[1]) ** 2 * S)
    l2 = (cr[1] + hr[1] <= cl[1] + hl[1]) or ((ct[1] + ht[1]) ** 2 * S <= (cl[1] + hl[1]) ** 3)
    v1 = (cl[2] - hl[2] <= cr[2] - hr[2]) or (cl[2] - hl[2] <= ct[2] - ht[2])
    v2 = (cr[2] + hr[2] <= cl[2] + hl[2]) or (ct[2] + ht[2] <= cl[2] + hl[2])
    return e1 and e2 and l1 and l2 and v1 and v2

def boxTRCutB_py(ce, he, ct, ht, cs, hs):

    if not (len(ce) == 3 and len(ct) == 3 and len(cs) == 3 and 0 <= ce[0] - he[0] and 0 <= ce[1] - he[1] and
            0 <= cs[0] - hs[0] and 0 <= cs[1] - hs[1]):
        return False
    S = 2 ** SC96
    t1 = (cs[0] - hs[0] <= ct[0] - ht[0]) or ((cs[0] - hs[0]) ** 2 * (ce[1] + he[1]) ** 3 <= (ce[0] - he[0]) ** 2 * 2 ** (3 * SC96))
    t2 = (ct[0] + ht[0] <= cs[0] + hs[0]) or ((ce[0] + he[0]) ** 2 * 2 ** (3 * SC96) <= (cs[0] + hs[0]) ** 2 * (ce[1] - he[1]) ** 3)
    r1 = (cs[1] - hs[1] <= ct[1] - ht[1]) or ((cs[1] - hs[1]) ** 2 * S <= (ce[1] - he[1]) ** 3)
    r2 = (ct[1] + ht[1] <= cs[1] + hs[1]) or ((ce[1] + he[1]) ** 3 <= (cs[1] + hs[1]) ** 2 * S)
    v1 = (cs[2] - hs[2] <= ce[2] - he[2]) or (cs[2] - hs[2] <= ct[2] - ht[2])
    v2 = (ce[2] + he[2] <= cs[2] + hs[2]) or (ct[2] + ht[2] <= cs[2] + hs[2])
    return t1 and t2 and r1 and r2 and v1 and v2

def ln_hull_tile_tr(tile, region):

    (ct, ht), (cr, hr) = tile, region
    ta, tb = ct[0] - ht[0], ct[0] + ht[0]
    ra, rb = ct[1] - ht[1], ct[1] + ht[1]
    if ta < 0 or ra < 0:
        return None
    S = 2 ** SC96
    e_lo = max(cr[0] - hr[0], (ta * ra) // S)
    e_hi = min(cr[0] + hr[0], -(-(tb * rb) // S))
    l_lo = max(cr[1] - hr[1], icbrt_floor(ra ** 2 * S))
    lt_ = icbrt_floor(rb ** 2 * S)
    while lt_ ** 3 < rb ** 2 * S:
        lt_ += 1
    l_hi = min(cr[1] + hr[1], lt_)
    v_lo, v_hi = max(cr[2] - hr[2], ct[2] - ht[2]), min(cr[2] + hr[2], ct[2] + ht[2])
    if (e_lo >= e_hi or e_lo < 0) and l_lo < l_hi and v_lo < v_hi and box_pos_overlap(tile, tr_region_gbox(region)):
        e_lo, e_hi = cr[0] - hr[0], cr[0] + hr[0]
    if e_lo >= e_hi or l_lo >= l_hi or v_lo >= v_hi or e_lo < 0:
        return None
    out = []
    for (a, b, ra_, rb_) in ((e_lo, e_hi, cr[0] - hr[0], cr[0] + hr[0]), (l_lo, l_hi, cr[1] - hr[1], cr[1] + hr[1]),
                             (v_lo, v_hi, cr[2] - hr[2], cr[2] + hr[2])):
        if (a + b) % 2:
            if a > ra_:
                a -= 1
            elif b < rb_:
                b += 1
            else:
                raise SystemExit('ln_hull_tile_tr: cannot centre inside the region')
        out.append((a, b))
    cs = [(a + b) // 2 for a, b in out]
    hs = [(b - a) // 2 for a, b in out]
    assert boxLNofTRB_py(cr, hr, ct, ht, cs, hs), ('ln_hull_tile_tr: check fails', tile, (cs, hs))
    return (cs, hs)

def tr_image_ends(ce, he):

    eLo, eHi = ce[0] - he[0], ce[0] + he[0]
    lLo, lHi = ce[1] - he[1], ce[1] + he[1]
    r_lo = int(math.isqrt(lLo ** 3 // 2 ** SC96))
    while r_lo > 0 and r_lo ** 2 * 2 ** SC96 > lLo ** 3:
        r_lo -= 1
    r_hi = int(math.isqrt(lHi ** 3 // 2 ** SC96)) + 1
    while lHi ** 3 > r_hi ** 2 * 2 ** SC96:
        r_hi += 1
    t_lo = int(math.isqrt(eLo ** 2 * 2 ** (3 * SC96) // max(lHi ** 3, 1)))
    while t_lo > 0 and t_lo ** 2 * lHi ** 3 > eLo ** 2 * 2 ** (3 * SC96):
        t_lo -= 1
    t_hi = int(math.isqrt(eHi ** 2 * 2 ** (3 * SC96) // max(lLo ** 3, 1))) + 1
    while eHi ** 2 * 2 ** (3 * SC96) > t_hi ** 2 * lLo ** 3:
        t_hi += 1
    return t_lo, t_hi, r_lo, r_hi

def tr_gbox_cut(lnbox, trb):

    ce, he = lnbox
    ct, ht = trb
    t_lo, t_hi, r_lo, r_hi = tr_image_ends(ce, he)
    img = [(t_lo, t_hi), (r_lo, r_hi), (ce[2] - he[2], ce[2] + he[2])]
    out = []
    for k in range(3):
        ta, tb = ct[k] - ht[k], ct[k] + ht[k]
        a, b = max(img[k][0], ta), min(img[k][1], tb)
        if a > b:
            a = b = (ta if img[k][1] < ta else tb)
        if (a + b) % 2:
            b += 1
        out.append((a, b))
    gb = ([(a + b) // 2 for a, b in out], [(b - a) // 2 for a, b in out])
    assert boxTRCutB_py(ce, he, ct, ht, gb[0], gb[1]), ('tr_gbox_cut: check fails', lnbox, trb, gb)
    return gb

def tr_region_gbox(region):

    ce, he = region
    t_lo, t_hi, r_lo, r_hi = tr_image_ends(ce, he)
    out = []
    for a, b in ((t_lo, t_hi), (r_lo, r_hi), (ce[2] - he[2], ce[2] + he[2])):
        if (a + b) % 2:
            b += 1
        out.append((a, b))
    G = ([(a + b) // 2 for a, b in out], [(b - a) // 2 for a, b in out])
    assert boxTRInB_py(ce, he, G[0], G[1]), ('tr_region_gbox: transport check fails', region, G)
    return G

def iroot_floor(n, k):

    if n <= 0:
        return 0
    x = 1 << ((n.bit_length() + k - 1) // k + 1)
    while True:
        y = ((k - 1) * x + n // x ** (k - 1)) // k
        if y >= x:
            break
        x = y
    while x ** k > n:
        x -= 1
    while (x + 1) ** k <= n:
        x += 1
    return x

def boxC5LInB_py(ce, he, cs, hs):

    if len(ce) != 3 or len(cs) != 3:
        return False
    eLo, eHi, lLo, lHi = ce[0] - he[0], ce[0] + he[0], ce[1] - he[1], ce[1] + he[1]
    tLo, tHi, rLo, rHi = cs[0] - hs[0], cs[0] + hs[0], cs[1] - hs[1], cs[1] + hs[1]
    S = 2 ** SC96
    return (0 <= eLo and 0 <= lLo and 0 <= tLo and 0 <= rLo and rLo ** 2 * S <= lLo ** 3 and lHi ** 3 <= rHi ** 2 * S and
            tLo ** 10 * lHi ** 3 <= eLo ** 2 * 2 ** (11 * SC96) and eHi ** 2 * 2 ** (11 * SC96) <= tHi ** 10 * lLo ** 3 and
            cs[2] - hs[2] <= ce[2] - he[2] and ce[2] + he[2] <= cs[2] + hs[2])

def boxC5LCutB_py(ce, he, ct, ht, cs, hs):

    if not (len(ce) == 3 and len(ct) == 3 and len(cs) == 3 and 0 <= ce[0] - he[0] and 0 <= ce[1] - he[1] and
            0 <= cs[0] - hs[0] and 0 <= cs[1] - hs[1]):
        return False
    S = 2 ** SC96
    t1 = (cs[0] - hs[0] <= ct[0] - ht[0]) or ((cs[0] - hs[0]) ** 10 * (ce[1] + he[1]) ** 3 <= (ce[0] - he[0]) ** 2 * 2 ** (11 * SC96))
    t2 = (ct[0] + ht[0] <= cs[0] + hs[0]) or ((ce[0] + he[0]) ** 2 * 2 ** (11 * SC96) <= (cs[0] + hs[0]) ** 10 * (ce[1] - he[1]) ** 3)
    r1 = (cs[1] - hs[1] <= ct[1] - ht[1]) or ((cs[1] - hs[1]) ** 2 * S <= (ce[1] - he[1]) ** 3)
    r2 = (ct[1] + ht[1] <= cs[1] + hs[1]) or ((ce[1] + he[1]) ** 3 <= (cs[1] + hs[1]) ** 2 * S)
    v1 = (cs[2] - hs[2] <= ce[2] - he[2]) or (cs[2] - hs[2] <= ct[2] - ht[2])
    v2 = (ce[2] + he[2] <= cs[2] + hs[2]) or (ct[2] + ht[2] <= cs[2] + hs[2])
    return t1 and t2 and r1 and r2 and v1 and v2

def boxLNofC5LB_py(cr, hr, ct, ht, cl, hl):

    if not (len(cr) == 3 and len(ct) == 3 and len(cl) == 3 and 0 <= ct[0] - ht[0] and 0 <= ct[1] - ht[1]):
        return False
    S = 2 ** SC96
    e1 = (cl[0] - hl[0] <= cr[0] - hr[0]) or ((cl[0] - hl[0]) * 2 ** (5 * SC96) <= (ct[0] - ht[0]) ** 5 * (ct[1] - ht[1]))
    e2 = (cr[0] + hr[0] <= cl[0] + hl[0]) or ((ct[0] + ht[0]) ** 5 * (ct[1] + ht[1]) <= (cl[0] + hl[0]) * 2 ** (5 * SC96))
    l1 = (cl[1] - hl[1] <= cr[1] - hr[1]) or ((cl[1] - hl[1]) ** 3 <= (ct[1] - ht[1]) ** 2 * S)
    l2 = (cr[1] + hr[1] <= cl[1] + hl[1]) or ((ct[1] + ht[1]) ** 2 * S <= (cl[1] + hl[1]) ** 3)
    v1 = (cl[2] - hl[2] <= cr[2] - hr[2]) or (cl[2] - hl[2] <= ct[2] - ht[2])
    v2 = (cr[2] + hr[2] <= cl[2] + hl[2]) or (ct[2] + ht[2] <= cl[2] + hl[2])
    return e1 and e2 and l1 and l2 and v1 and v2

def c5l_image_ends(ce, he):

    eLo, eHi = ce[0] - he[0], ce[0] + he[0]
    lLo, lHi = ce[1] - he[1], ce[1] + he[1]
    _a, _b, r_lo, r_hi = tr_image_ends(ce, he)
    t_lo = iroot_floor(eLo ** 2 * 2 ** (11 * SC96) // max(lHi ** 3, 1), 10)
    while t_lo > 0 and t_lo ** 10 * lHi ** 3 > eLo ** 2 * 2 ** (11 * SC96):
        t_lo -= 1
    t_hi = iroot_floor(eHi ** 2 * 2 ** (11 * SC96) // max(lLo ** 3, 1), 10) + 1
    while eHi ** 2 * 2 ** (11 * SC96) > t_hi ** 10 * lLo ** 3:
        t_hi += 1
    return t_lo, t_hi, r_lo, r_hi

def c5l_image_box(lnbox):

    ce, he = lnbox
    t_lo, t_hi, r_lo, r_hi = c5l_image_ends(ce, he)
    out = []
    for a, b in ((t_lo, t_hi), (r_lo, r_hi), (ce[2] - he[2], ce[2] + he[2])):
        if (a + b) % 2:
            b += 1
        out.append((a, b))
    gb = ([(a + b) // 2 for a, b in out], [(b - a) // 2 for a, b in out])
    assert boxC5LInB_py(list(ce), list(he), gb[0], gb[1]), ('c5l_image_box: transport check fails', lnbox, gb)
    return gb

def c5l_region_gbox(region):
    return c5l_image_box(region)

def ln_hull_tile_c5l(tile, region):

    (ct, ht), (cr, hr) = tile, region
    ta, tb = ct[0] - ht[0], ct[0] + ht[0]
    ra, rb = ct[1] - ht[1], ct[1] + ht[1]
    if ta < 0 or ra < 0:
        return None
    S = 2 ** SC96
    e_lo = max(cr[0] - hr[0], (ta ** 5 * ra) // 2 ** (5 * SC96))
    e_hi = min(cr[0] + hr[0], -(-(tb ** 5 * rb) // 2 ** (5 * SC96)))
    l_lo = max(cr[1] - hr[1], icbrt_floor(ra ** 2 * S))
    lt_ = icbrt_floor(rb ** 2 * S)
    while lt_ ** 3 < rb ** 2 * S:
        lt_ += 1
    l_hi = min(cr[1] + hr[1], lt_)
    v_lo, v_hi = max(cr[2] - hr[2], ct[2] - ht[2]), min(cr[2] + hr[2], ct[2] + ht[2])
    if (e_lo >= e_hi or e_lo < 0) and l_lo < l_hi and v_lo < v_hi and box_pos_overlap(tile, c5l_region_gbox(region)):
        e_lo, e_hi = cr[0] - hr[0], cr[0] + hr[0]
    if e_lo >= e_hi or l_lo >= l_hi or v_lo >= v_hi or e_lo < 0:
        return None
    out = []
    for (a, b, ra_, rb_) in ((e_lo, e_hi, cr[0] - hr[0], cr[0] + hr[0]), (l_lo, l_hi, cr[1] - hr[1], cr[1] + hr[1]),
                             (v_lo, v_hi, cr[2] - hr[2], cr[2] + hr[2])):
        if (a + b) % 2:
            if a > ra_:
                a -= 1
            elif b < rb_:
                b += 1
            else:
                raise SystemExit('ln_hull_tile_c5l: cannot centre inside the region')
        out.append((a, b))
    cs = [(a + b) // 2 for a, b in out]
    hs = [(b - a) // 2 for a, b in out]
    assert boxLNofC5LB_py(cr, hr, ct, ht, cs, hs), ('ln_hull_tile_c5l: check fails', tile, (cs, hs))
    return (cs, hs)

def c5l_gbox_cut(lnbox, cb):

    ce, he = lnbox
    ct, ht = cb
    t_lo, t_hi, r_lo, r_hi = c5l_image_ends(ce, he)
    img = [(t_lo, t_hi), (r_lo, r_hi), (ce[2] - he[2], ce[2] + he[2])]
    out = []
    for k in range(3):
        ta, tb = ct[k] - ht[k], ct[k] + ht[k]
        a, b = max(img[k][0], ta), min(img[k][1], tb)
        if a > b:
            a = b = (ta if img[k][1] < ta else tb)
        if (a + b) % 2:
            b += 1
        out.append((a, b))
    gb = ([(a + b) // 2 for a, b in out], [(b - a) // 2 for a, b in out])
    assert boxC5LCutB_py(ce, he, ct, ht, gb[0], gb[1]), ('c5l_gbox_cut: check fails', lnbox, cb, gb)
    return gb

def c5l_cell(loc, h):

    return ('(ivMem_of_cellBase (by decide) ⟨UREC.PinC5L.inBox_c5lPins_of_boxC5LInB hpinB_%d hR.2.1 hR.2.2 %s, '
            '(by rw [UREC.PinC5L.c5lPins_0]; exact UREC.PinC5L.tC5L_pos hR.2.1 hR.2.2), '
            '(by rw [UREC.PinC5L.c5lPins_1]; exact UREC.PinC5L.rC5L_pos hR.2.2)⟩)' % (loc, h))

def nt_rect_boxes(ntb, region, ratio=1.25, emin=None):

    sa, sb = ntb[0][1] - ntb[1][1], ntb[0][1] + ntb[1][1]
    ea, eb = ntb[0][0] - ntb[1][0], ntb[0][0] + ntb[1][0]
    va, vb = ntb[0][2] - ntb[1][2], ntb[0][2] + ntb[1][2]
    re_lo, re_hi = region[0][0] - region[1][0], region[0][0] + region[1][0]
    rl_lo, rl_hi = region[0][1] - region[1][1], region[0][1] + region[1][1]
    rv_lo, rv_hi = region[0][2] - region[1][2], region[0][2] + region[1][2]
    v_lo, v_hi = max(va, rv_lo), min(vb, rv_hi)
    if v_lo >= v_hi or sa < 0:
        return []
    e_lo, e_hi = max(ea, re_lo), min(eb, re_hi)
    if emin is None:
        emin = 1 << 70
    e_lo = max(e_lo, emin)
    out = []
    e1 = e_lo
    while e1 < e_hi:
        e2 = min(e_hi, int(e1 * ratio) + 1)
        l1 = icbrt_floor(sa ** 12 * e2 ** 2 >> NT_SHIFT)
        while l1 ** 3 * 2 ** NT_SHIFT < sa ** 12 * e2 ** 2:
            l1 += 1
        l2 = icbrt_floor((sb ** 12 * e1 ** 2) >> NT_SHIFT)
        l1, l2 = max(l1, rl_lo), min(l2, rl_hi)
        if l1 < l2:
            box = [[e1, e2], [l1, l2], [v_lo, v_hi]]
            for k in range(3):
                if (box[k][0] + box[k][1]) % 2:
                    box[k][1] -= 1
            if all(box[k][0] < box[k][1] for k in range(3)):
                cs = [(box[k][0] + box[k][1]) // 2 for k in range(3)]
                hs = [(box[k][1] - box[k][0]) // 2 for k in range(3)]
                assert boxNTInB_py(cs, hs, ntb[0], ntb[1]), ('nt_rect_boxes: transport check fails', cs, hs)
                out.append((cs, hs))
        e1 = e2
    return out

def nt_gbox(lnbox, ntb):

    ce, he = lnbox
    eLo, eHi = ce[0] - he[0], ce[0] + he[0]
    lLo, lHi = ce[1] - he[1], ce[1] + he[1]

    s_lo = i12root_floor(lLo ** 3 * 2 ** NT_SHIFT // max(eHi ** 2, 1))
    while s_lo > 0 and s_lo ** 12 * eHi ** 2 > lLo ** 3 * 2 ** NT_SHIFT:
        s_lo -= 1
    s_hi = i12root_floor(lHi ** 3 * 2 ** NT_SHIFT // max(eLo ** 2, 1)) + 1
    while lHi ** 3 * 2 ** NT_SHIFT > s_hi ** 12 * eLo ** 2:
        s_hi += 1
    sa, sb = ntb[0][1] - ntb[1][1], ntb[0][1] + ntb[1][1]
    lo, hi = max(s_lo, sa), min(s_hi, sb)
    if (lo + hi) % 2:
        if hi < sb:
            hi += 1
        elif lo > sa:
            lo -= 1
        else:
            raise SystemExit('nt_gbox: cannot fix parity inside the NT leaf box')
    gb = ([ce[0], (lo + hi) // 2, ce[2]], [he[0], (hi - lo) // 2, he[2]])
    assert boxNTInB_py(ce, he, gb[0], gb[1]), ('nt_gbox: transport check fails', lnbox, gb)
    return gb

def boxNTCutB_py(ce, he, ct, ht, cs, hs):

    if not (len(ce) == 3 and len(ct) == 3 and len(cs) == 3):
        return False
    if not (0 <= ce[0] - he[0] and 0 <= ce[1] - he[1] and 0 <= cs[1] - hs[1]):
        return False
    S11 = 2 ** NT_SHIFT
    return (((cs[0] - hs[0] <= ce[0] - he[0]) or (cs[0] - hs[0] <= ct[0] - ht[0])) and
            ((ce[0] + he[0] <= cs[0] + hs[0]) or (ct[0] + ht[0] <= cs[0] + hs[0])) and
            ((cs[2] - hs[2] <= ce[2] - he[2]) or (cs[2] - hs[2] <= ct[2] - ht[2])) and
            ((ce[2] + he[2] <= cs[2] + hs[2]) or (ct[2] + ht[2] <= cs[2] + hs[2])) and
            ((cs[1] - hs[1] <= ct[1] - ht[1]) or ((cs[1] - hs[1]) ** 12 * (ce[0] + he[0]) ** 2 <= (ce[1] - he[1]) ** 3 * S11)) and
            ((ct[1] + ht[1] <= cs[1] + hs[1]) or ((ce[1] + he[1]) ** 3 * S11 <= (cs[1] + hs[1]) ** 12 * (ce[0] - he[0]) ** 2)))

def boxLNofNTB_py(cr, hr, ct, ht, cl, hl):

    if not (len(cr) == 3 and len(ct) == 3 and len(cl) == 3 and 0 <= ct[1] - ht[1]):
        return False
    S11 = 2 ** NT_SHIFT
    e1 = (cl[0] - hl[0] <= cr[0] - hr[0]) or (cl[0] - hl[0] <= ct[0] - ht[0])
    e2 = (cr[0] + hr[0] <= cl[0] + hl[0]) or (ct[0] + ht[0] <= cl[0] + hl[0])
    v1 = (cl[2] - hl[2] <= cr[2] - hr[2]) or (cl[2] - hl[2] <= ct[2] - ht[2])
    v2 = (cr[2] + hr[2] <= cl[2] + hl[2]) or (ct[2] + ht[2] <= cl[2] + hl[2])
    l1 = ((cl[1] - hl[1] <= cr[1] - hr[1]) or
          (0 <= cr[0] - hr[0] and (cl[1] - hl[1]) ** 3 * S11 <= (ct[1] - ht[1]) ** 12 * (cr[0] - hr[0]) ** 2) or
          (0 <= ct[0] - ht[0] and (cl[1] - hl[1]) ** 3 * S11 <= (ct[1] - ht[1]) ** 12 * (ct[0] - ht[0]) ** 2))
    l2 = ((cr[1] + hr[1] <= cl[1] + hl[1]) or
          ((ct[1] + ht[1]) ** 12 * (cr[0] + hr[0]) ** 2 <= (cl[1] + hl[1]) ** 3 * S11) or
          ((ct[1] + ht[1]) ** 12 * (ct[0] + ht[0]) ** 2 <= (cl[1] + hl[1]) ** 3 * S11))
    return e1 and e2 and v1 and v2 and l1 and l2

def ln_hull_tile(tile, region):

    (ct, ht), (cr, hr) = tile, region
    e_lo, e_hi = max(cr[0] - hr[0], ct[0] - ht[0]), min(cr[0] + hr[0], ct[0] + ht[0])
    v_lo, v_hi = max(cr[2] - hr[2], ct[2] - ht[2]), min(cr[2] + hr[2], ct[2] + ht[2])
    if e_lo >= e_hi or v_lo >= v_hi or e_lo < 0:
        return None
    sa, sb = ct[1] - ht[1], ct[1] + ht[1]
    if sa < 0:
        return None
    S11 = 2 ** NT_SHIFT
    l1 = icbrt_floor((sa ** 12 * e_lo ** 2) >> NT_SHIFT)
    while l1 > 0 and l1 ** 3 * S11 > sa ** 12 * e_lo ** 2:
        l1 -= 1
    l2 = icbrt_floor((sb ** 12 * e_hi ** 2) >> NT_SHIFT) + 1
    while l2 ** 3 * S11 < sb ** 12 * e_hi ** 2:
        l2 += 1
    rl_lo, rl_hi = cr[1] - hr[1], cr[1] + hr[1]
    lo, hi = max(l1, rl_lo), min(l2, rl_hi)
    if lo >= hi:
        return None
    out = []
    for (a, b, ra, rb) in ((e_lo, e_hi, cr[0] - hr[0], cr[0] + hr[0]), (lo, hi, rl_lo, rl_hi), (v_lo, v_hi, cr[2] - hr[2], cr[2] + hr[2])):
        if (a + b) % 2:
            if a > ra:
                a -= 1
            elif b < rb:
                b += 1
            else:
                raise SystemExit('ln_hull_tile: cannot centre inside the region')
        out.append((a, b))
    cs = [(a + b) // 2 for a, b in out]
    hs = [(b - a) // 2 for a, b in out]
    assert boxLNofNTB_py(cr, hr, ct, ht, cs, hs), ('ln_hull_tile: check fails', tile, (cs, hs))
    return (cs, hs)

def nt_gbox_cut(lnbox, ntb):

    ce, he = lnbox
    ct, ht = ntb
    eLo, eHi = ce[0] - he[0], ce[0] + he[0]
    lLo, lHi = ce[1] - he[1], ce[1] + he[1]
    s_lo = i12root_floor(lLo ** 3 * 2 ** NT_SHIFT // max(eHi ** 2, 1))
    while s_lo > 0 and s_lo ** 12 * eHi ** 2 > lLo ** 3 * 2 ** NT_SHIFT:
        s_lo -= 1
    s_hi = i12root_floor(lHi ** 3 * 2 ** NT_SHIFT // max(eLo ** 2, 1)) + 1
    while lHi ** 3 * 2 ** NT_SHIFT > s_hi ** 12 * eLo ** 2:
        s_hi += 1
    img = [(eLo, eHi), (s_lo, s_hi), (ce[2] - he[2], ce[2] + he[2])]
    out = []
    for k in range(3):
        ta, tb = ct[k] - ht[k], ct[k] + ht[k]
        a, b = max(img[k][0], ta), min(img[k][1], tb)
        if a > b:
            a = b = (ta if img[k][1] < ta else tb)
        if (a + b) % 2:
            b += 1
        out.append((a, b))
    gb = ([(a + b) // 2 for a, b in out], [(b - a) // 2 for a, b in out])
    assert boxNTCutB_py(ce, he, ct, ht, gb[0], gb[1]), ('nt_gbox_cut: check fails', lnbox, ntb, gb)
    return gb

def nt_region_gbox(region, unit=1 << int(os.environ.get('NTGUNIT') or 89)):

    ce, he = region
    eLo, eHi = ce[0] - he[0], ce[0] + he[0]
    lLo, lHi = ce[1] - he[1], ce[1] + he[1]
    s_lo = i12root_floor(lLo ** 3 * 2 ** NT_SHIFT // max(eHi ** 2, 1))
    while s_lo > 0 and s_lo ** 12 * eHi ** 2 > lLo ** 3 * 2 ** NT_SHIFT:
        s_lo -= 1
    s_hi = i12root_floor(lHi ** 3 * 2 ** NT_SHIFT // max(eLo ** 2, 1)) + 1
    while lHi ** 3 * 2 ** NT_SHIFT > s_hi ** 12 * eLo ** 2:
        s_hi += 1
    s_lo = (s_lo // unit) * unit
    s_hi = -((-s_hi) // unit) * unit
    if ((s_lo + s_hi) // unit) % 2:
        if os.environ.get('NTGPAR') == 'lo' and s_lo >= unit:
            s_lo -= unit
        else:
            s_hi += unit
    G = ([ce[0], (s_lo + s_hi) // 2, ce[2]], [he[0], (s_hi - s_lo) // 2, he[2]])
    assert boxNTInB_py(ce, he, G[0], G[1]), ('nt_region_gbox: transport check fails', region, G)
    return G

def box_sub(c, h, C, H):

    return len(C) <= len(c) and all(C[i] - H[i] <= c[i] - h[i] and c[i] + h[i] <= C[i] + H[i] for i in range(len(C)))

def tile_cov_tree(node, tiles, depth=0, maxd=48):

    c, h = node
    for a, (C, H) in enumerate(tiles):
        if box_sub(c, h, C, H):
            return ('lf', a)
    if depth >= maxd:
        return None
    lo_ = [c[k] - h[k] for k in range(3)]
    hi_ = [c[k] + h[k] for k in range(3)]
    best = None
    for k in (2, 1, 0):
        if h[k] % 2 or h[k] == 0:
            continue
        cuts = [x for (C, H) in tiles for x in (C[k] - H[k], C[k] + H[k]) if lo_[k] < x < hi_[k]]
        if cuts:
            best = k
            break
    if best is None:
        for k in (1, 2, 0):
            if h[k] % 2 == 0 and h[k] > 0:
                best = k
                break
    if best is None:
        return None
    k = best
    hh = h[k] // 2
    nlo = ([c[j] if j != k else c[k] - hh for j in range(3)], [h[j] if j != k else hh for j in range(3)])
    nhi = ([c[j] if j != k else c[k] + hh for j in range(3)], [h[j] if j != k else hh for j in range(3)])
    tl = tile_cov_tree(nlo, tiles, depth + 1, maxd)
    if tl is None:
        return None
    th = tile_cov_tree(nhi, tiles, depth + 1, maxd)
    if th is None:
        return None
    return ('sp', k, tl, th)

def tile_tree_used(t, acc):
    if t[0] == 'lf':
        acc.add(t[1])
    else:
        tile_tree_used(t[2], acc)
        tile_tree_used(t[3], acc)
    return acc

def tile_tree_remap(t, mp):
    if t[0] == 'lf':
        return ('lf', mp[t[1]])
    return ('sp', t[1], tile_tree_remap(t[2], mp), tile_tree_remap(t[3], mp))

def tile_tree_lean(t):
    if t[0] == 'lf':
        return '.lf %d' % t[1]
    return '.sp %d (%s) (%s)' % (t[1], tile_tree_lean(t[2]), tile_tree_lean(t[3]))

def hull_disc(ds):

    if not ds or any(d is None for d in ds):
        return None
    import math as _m
    re_c = (min(d[0] - d[2] for d in ds) + max(d[0] + d[2] for d in ds)) // 2
    im_c = (min(d[1] - d[2] for d in ds) + max(d[1] + d[2] for d in ds)) // 2
    R = 0
    for (re_, im_, r_) in ds:
        d2 = (re_ - re_c) ** 2 + (im_ - im_c) ** 2
        s_ = _m.isqrt(d2)
        if s_ * s_ < d2:
            s_ += 1
        R = max(R, s_ + r_)
    for (re_, im_, r_) in ds:
        assert r_ <= R and (re_ - re_c) ** 2 + (im_ - im_c) ** 2 <= (R - r_) ** 2
    return (re_c, im_c, R)

def frac96(s):

    from fractions import Fraction as F_
    x = F_(s) * (1 << 96)
    assert x.denominator == 1, ('frac96: not a multiple of 2^-96', s)
    return int(x)

def nt_blocks(G):

    wsa = frac96(os.environ.get('NTGS_A', '1/16'))
    wsb = frac96(os.environ.get('NTGS_B', '1/64'))
    wv = frac96(os.environ.get('NTGV', '1/16'))
    zb = frac96(os.environ.get('NTZB', '9/16'))
    (c, h) = G
    eLo, eHi = c[0] - h[0], c[0] + h[0]
    sLo, sHi = c[1] - h[1], c[1] + h[1]
    vLo, vHi = c[2] - h[2], c[2] + h[2]
    sf = set()
    x = (sLo // wsa + 1) * wsa
    while x < min(sHi, zb):
        sf.add(x)
        x += wsa
    if sLo < zb < sHi:
        sf.add(zb)
    x = (max(sLo, zb) // wsb + 1) * wsb
    while x < sHi:
        sf.add(x)
        x += wsb
    sps = [sLo] + sorted(sf) + [sHi]
    vf = set()
    x = (vLo // wv + 1) * wv
    while x < vHi:
        vf.add(x)
        x += wv
    vps = [vLo] + sorted(vf) + [vHi]
    assert (eLo + eHi) % 2 == 0
    outb = []
    for i in range(len(sps) - 1):
        for j in range(len(vps) - 1):
            a, b, va, vb = sps[i], sps[i + 1], vps[j], vps[j + 1]
            assert (a + b) % 2 == 0 and (va + vb) % 2 == 0, ('nt_blocks: odd block ends', a, b, va, vb)
            outb.append(([(eLo + eHi) // 2, (a + b) // 2, (va + vb) // 2], [(eHi - eLo) // 2, (b - a) // 2, (vb - va) // 2]))
    return outb

def box_pos_overlap(t, b):

    return all(abs(t[0][k] - b[0][k]) < t[1][k] + b[1][k] for k in range(3))

def dblbox(b):
    return ([2 * x for x in b[0]], [2 * x for x in b[1]])

def box_cut_tree(node, boxes, idx=None, depth=0, maxd=64):

    if idx is None:
        idx = list(range(len(boxes)))
    lo_ = [node[0][k] - node[1][k] for k in range(3)]
    hi_ = [node[0][k] + node[1][k] for k in range(3)]

    def dbx(a):
        C, H = boxes[a]
        return [(2 * (C[k] - H[k]), 2 * (C[k] + H[k])) for k in range(3)]
    for a in idx:
        d = dbx(a)
        if all(d[k][0] <= lo_[k] and hi_[k] <= d[k][1] for k in range(3)):
            return ('lf', a)
    cand = [a for a in idx if all(dbx(a)[k][0] <= hi_[k] and lo_[k] <= dbx(a)[k][1] for k in range(3))]
    if not cand or depth >= maxd:
        return None
    best = None
    for k in range(3):
        for a in cand:
            for x in dbx(a)[k]:
                if lo_[k] < x < hi_[k]:
                    w = min(x - lo_[k], hi_[k] - x)
                    if best is None or w > best[0]:
                        best = (w, k, x)
    if best is None:
        return None
    _, k, x = best
    a, ha, b, hb = (lo_[k] + x) // 2, (x - lo_[k]) // 2, (x + hi_[k]) // 2, (hi_[k] - x) // 2
    nlo = ([node[0][j] if j != k else a for j in range(3)], [node[1][j] if j != k else ha for j in range(3)])
    nhi = ([node[0][j] if j != k else b for j in range(3)], [node[1][j] if j != k else hb for j in range(3)])
    tl = box_cut_tree(nlo, boxes, cand, depth + 1, maxd)
    if tl is None:
        return None
    th = box_cut_tree(nhi, boxes, cand, depth + 1, maxd)
    if th is None:
        return None
    return ('cut', k, a, ha, b, hb, tl, th)

def cut_tree_used(t, acc):
    if t[0] == 'lf':
        acc.add(t[1])
    else:
        cut_tree_used(t[6], acc)
        cut_tree_used(t[7], acc)
    return acc

def cut_tree_remap(t, mp):
    if t[0] == 'lf':
        return ('lf', mp[t[1]])
    return ('cut', t[1], t[2], t[3], t[4], t[5], cut_tree_remap(t[6], mp), cut_tree_remap(t[7], mp))

def cut_tree_lean(t):
    if t[0] == 'lf':
        return '.lf %d' % t[1]
    return '.cut %d (%d) %d (%d) %d (%s) (%s)' % (t[1], t[2], t[3], t[4], t[5], cut_tree_lean(t[6]), cut_tree_lean(t[7]))

def nt_image_box(base):

    ce, he = base
    eLo, eHi = ce[0] - he[0], ce[0] + he[0]
    lLo, lHi = ce[1] - he[1], ce[1] + he[1]
    if eLo <= 0 or lLo <= 0:
        return None
    s_lo = i12root_floor(lLo ** 3 * 2 ** NT_SHIFT // eHi ** 2)
    while s_lo > 0 and s_lo ** 12 * eHi ** 2 > lLo ** 3 * 2 ** NT_SHIFT:
        s_lo -= 1
    s_hi = i12root_floor(lHi ** 3 * 2 ** NT_SHIFT // eLo ** 2) + 1
    while lHi ** 3 * 2 ** NT_SHIFT > s_hi ** 12 * eLo ** 2:
        s_hi += 1
    if (s_lo + s_hi) % 2:
        s_hi += 1
    nb = ([ce[0], (s_lo + s_hi) // 2, ce[2]], [he[0], (s_hi - s_lo) // 2, he[2]])
    assert boxNTInB_py(ce, he, nb[0], nb[1]), ('nt_image_box: transport check fails', base, nb)
    return nb

def f96(x):
    from fractions import Fraction as F_
    return str(F_(x, 1 << 96))

def ilit(x):
    return '(%d : ℤ)' % x

def nlit(x):
    return '(%d : ℕ)' % x

def lohi(cs, hs):
    return [cs[a] - hs[a] for a in range(3)], [cs[a] + hs[a] for a in range(3)]

def contains(big, small):
    (C, H), (c, h) = big, small
    return all(C[a] - H[a] <= c[a] - h[a] and c[a] + h[a] <= C[a] + H[a] for a in range(3))

def overlap(b1, b2):
    (c1, h1), (c2, h2) = b1, b2
    return all(abs(c1[a] - c2[a]) <= h1[a] + h2[a] for a in range(3))

def half(box, a):
    c, h = box
    assert h[a] % 2 == 0, 'odd half-width on axis %d' % a
    hh = h[a] // 2
    lo = (c[:a] + [c[a] - hh] + c[a + 1:], h[:a] + [hh] + h[a + 1:])
    hi = (c[:a] + [c[a] + hh] + c[a + 1:], h[:a] + [hh] + h[a + 1:])
    return lo, hi

def sub_comp_aff(LN, ly, comp, cl, hl, cc, hc):

    from fractions import Fraction as Fr
    import math
    D = 2 * ly.d + 1
    s = [Fr(cc[i] - cl[i], hl[i]) for i in range(3)]
    r = [Fr(hc[i], hl[i]) for i in range(3)]
    pw = {}

    def pexp(i, n):
        if (i, n) not in pw:
            row = [1]
            for k in range(n):
                row.append(row[-1] * (n - k) // (k + 1))
            pw[(i, n)] = [row[k] * s[i] ** (n - k) * r[i] ** k for k in range(n + 1)]
        return pw[(i, n)]
    acc = {}
    for idx, c in LN.coeffs(ly, comp).items():
        e = (idx % D, (idx // D) % D, idx // (D * D))
        p0, p1, p2 = pexp(0, e[0]), pexp(1, e[1]), pexp(2, e[2])
        for k0, x0 in enumerate(p0):
            if not x0:
                continue
            for k1, x1 in enumerate(p1):
                if not x1:
                    continue
                cx = c * x0 * x1
                for k2, x2 in enumerate(p2):
                    if not x2:
                        continue
                    j = k0 + k1 * D + k2 * D * D
                    acc[j] = acc.get(j, 0) + cx * x2
    out = {}
    for j, v in acc.items():
        q = math.floor(v + Fr(1, 2))
        if q:
            out[j] = q
    return LN.from_coeffs(ly, out)

def sub_rec_aff(LN, ly, rec, cl, hl, cc, hc):

    def pr(p):
        return (sub_comp_aff(LN, ly, p[0], cl, hl, cc, hc), sub_comp_aff(LN, ly, p[1], cl, hl, cc, hc))
    r = dict(rec)
    r['cen'] = [pr(p) for p in rec['cen']]
    r['Y'] = [[pr(p) for p in row] for row in rec['Y']]
    r['seed'] = [pr(p) for p in rec['seed']]
    r['atoms'] = []
    return r

def load_leaf_ts(roots, mod, cache):
    if mod in cache:
        return cache[mod]
    rel = mod.replace('.', '/') + '.lean'
    path = next((os.path.join(r, rel) for r in roots if os.path.exists(os.path.join(r, rel))), None)
    if path is None:
        raise SystemExit('leaf source not found: %s' % rel)
    recs, order = {}, None
    pat = re.compile(r'^noncomputable def (R\d+) : TubeC := ⟨(\d+), \[\(\((?:nathex% "([0-9a-f]+)"|nat_lit (\d+))\)')
    with open(path) as f:
        for line in f:
            m = pat.match(line)
            if m:
                x = int(m.group(3), 16) if m.group(3) is not None else int(m.group(4))
                recs[m.group(1)] = {'kind': int(m.group(2)), 'cen': [(x, 0)], 'rad': [], 'Y': [], 'seed': [], 'atoms': [],
                                    'keys': []}
            elif line.startswith('noncomputable def TS : List TubeC := ['):
                order = [t.strip() for t in line.split('[', 1)[1].rsplit(']', 1)[0].split(',') if t.strip()]
    assert order is not None, 'no TS in %s' % path
    cache[mod] = [recs[t] for t in order]
    return cache[mod]

def emit_w2_module(NC, mod, kopen, kmap, base, lvs, sroot):

    spec = {'kinds': kopen, 'kmap': kmap}
    imps = ['NECK1H.CellKitV3', 'PTMCore1.CompactV3', 'UREC.W2SemV1', W2KILL]
    lms = []
    for l in lvs:
        if l['mod'] not in lms:
            lms.append(l['mod'])
    for lm in lms:
        imps += [lm, lm + 'Facts']
    if any('KindsW2EV3' in NC.kt_of(spec, lm) for lm in lms):
        imps.append('UREC.LNW2E.GlueW2E3V1')
    if any(is_w2r(l) for l in lvs):
        imps += ['SM1K.W2ZV1', 'KD8W2.GlueW2RV1']
    L = ['import %s' % m for m in dict.fromkeys(imps)] + HDR + [
        '/-! # %s (dapT1b1; py/gen_urec_region_v5.py): corner chart-W2 single records (CellRec2 via UREC.W2Rec.w2rec: hTex = '
        'UREC.W2Sem.hTex_W2, kills %s), %d records -/' % (mod, W2KILL, len(lvs)), '', 'namespace %s' % mod, '',
        ('open PTM PTMCore1 %s' % kopen) if kopen else 'open PTM PTMCore1', '',
        'theorem hL : LayOK %s := ⟨%s_ok, by decide, by decide⟩' % (LAY, LAY), '',
        'noncomputable abbrev CSc : List ℤ := [%s]' % ', '.join('(%d : ℤ)' % v for v in base[0]),
        'noncomputable abbrev HSc : List ℕ := [%s]' % ', '.join('(%d : ℕ)' % v for v in base[1]),
        'def inBase (P : ℕ → ℝ) : Prop := NECK1H.Cell.cellBase CSc HSc P', '']
    for a, lm in enumerate(lms):
        L.append('theorem cont_%d : NECK1H.Cell.boxInB CSc HSc %s.CS %s.HS = true := by decide' % (a, lm, lm))
    L.append('')
    for n, l in enumerate(lvs):
        lm, i, j = l['mod'], l['iF'], l['jU']
        a = lms.index(lm)
        kt = NC.kt_of(spec, lm)
        at = NC.parse_atoms(l['atoms'])
        pos = {(t, o): lv for (t, o, lv) in at}
        L.append('noncomputable abbrev KU_%d : Kind := %s.getD (%s.TS.getD %d default).kind default' % (n, kt, lm, j))
        L.append('noncomputable abbrev tU_%d : Tube := decTubeS %s (%s.TS.getD %d default)' % (n, LAY, lm, j))
        L.append('noncomputable abbrev KF_%d : Kind := %s.getD (%s.TS.getD %d default).kind default' % (n, kt, lm, i))
        L.append('noncomputable abbrev tF_%d : Tube := decTubeS %s (%s.TS.getD %d default)' % (n, LAY, lm, i))
        sig = '%s %s.CS %s.HS KU_%d tU_%d KF_%d tF_%d' % (LAY, lm, lm, n, n, n, n)
        L.append('theorem hD_%d : TubeFactsDC %s :=' % (n, sig))
        L.append('  %s.dep_facts hL (i := %d) (j := %d) (by decide) (by decide) rfl rfl (by decide) (by decide)' % (l['fns'], i, j))
        L.append('theorem hG2_%d : tU_%d.cen.length = 2 := by decide +kernel' % (n, n))
        L.append('theorem hmF_%d : KF_%d.m = 6 := by decide +kernel' % (n, n))
        L.append('theorem at_%d : tF_%d.atoms = %s := by decide +kernel' % (n, n, NC.atoms_lean(at)))

        gec = {}

        def ge(o):
            if o in gec:
                return gec[o]
            if ('ge', o) not in pos:
                raise SystemExit('W2 record %s / %d: atom ge out %d missing (%s)' % (lm, i, o, l['atoms']))
            nm = 'a_%d_g%d' % (n, o)
            gec[o] = ('(by norm_num : 0 < %d)' % pos[('ge', o)], nm)
            L.append('theorem %s : KA.ge (.out %d) %d ∈ tF_%d.atoms := by rw [at_%d]; decide' % (nm, o, pos[('ge', o)], n, n))
            return '(by norm_num : 0 < %d)' % pos[('ge', o)], nm
        side = 'rfl rfl rfl hmF_%d (by decide) hG2_%d hD_%d' % (n, n, n)
        hex_r = ('UREC.W2Sem.hTex_W2 rfl (by decide) rfl rfl hG2_%d rfl rfl hmF_%d hD_%d P (NECK1H.Cell.inBox_mono cont_%d hP.1)' % (n, n, n, a))
        if is_w2r(l):
            L.append('theorem hB_%d : KD8W2.GlueW2R.w2B tF_%d.atoms = true := by decide +kernel' % (n, n))
            L.append('noncomputable def rec_%d : SM1K.W2Z.RecZ %s inBase :=' % (n, LAY))
            L.append("  SM1K.W2Z.mk' %s.CS %s.HS KU_%d tU_%d KF_%d tF_%d hmF_%d (fun P hP => ⟨hP.2.1, hP.2.2⟩)" % (lm, lm, n, n, n, n, n))
            L.append('    (fun P hP => %s)' % hex_r)
            for nm_ in ('hkill_R', 'hdom_R', 'hTnz_R'):
                L.append('    (KD8W2.GlueW2R.%s %s hB_%d)' % (nm_, side, n))
            L.append('')
            continue
        WK = W2KILL3 if 'KindsW2EV3' in kt else W2KILL
        if WK == W2KILL3 and ('imNe', 0) in pos:
            L.append('theorem a_%d_m0 : KA.imNe (.out 0) ∈ tF_%d.atoms := by rw [at_%d]; decide' % (n, n, n))
            kill = '%s.hkill_T2 %s a_%d_m0' % (WK, side, n)
        elif WK == W2KILL3 and (('ge', 1) in pos and ('ge', 2) in pos or ('ge', 3) in pos and ('ge', 4) in pos):
            r_ = (1, 2) if ('ge', 1) in pos and ('ge', 2) in pos else (3, 4)
            gs = [ge(o) for o in r_ + (5, 6, 7, 8)]
            kill = "%s.hkill_K%d' %s %s %s" % (WK, 1 if r_ == (1, 2) else 2, side, ' '.join(x[0] for x in gs), ' '.join(x[1] for x in gs))
        elif WK == W2KILL3:
            raise SystemExit('W2E record %s / %d: no kill route in %s' % (lm, i, l['atoms']))
        elif ('ge', 1) in pos and ('ge', 2) in pos:
            (p1, a1), (p2, a2) = ge(1), ge(2)
            kill = '%s.hkill_K1 %s %s %s %s %s' % (W2KILL, side, p1, p2, a1, a2)
        elif ('ge', 3) in pos and ('ge', 4) in pos:
            (p3, a3), (p4, a4) = ge(3), ge(4)
            kill = '%s.hkill_K2 %s %s %s %s %s' % (W2KILL, side, p3, p4, a3, a4)
        elif ('imNe', 0) in pos:
            L.append('theorem a_%d_m0 : KA.imNe (.out 0) ∈ tF_%d.atoms := by rw [at_%d]; decide' % (n, n, n))
            kill = '%s.hkill_T2 %s a_%d_m0' % (W2KILL, side, n)
        else:
            raise SystemExit('W2 record %s / %d: no kill route in %s' % (lm, i, l['atoms']))
        (p5, a5), (p6, a6), (p9, a9) = ge(5), ge(6), ge(9)
        (p7, a7), (p8, a8) = ge(7), ge(8)
        dom = '%s.hdom %s %s %s %s %s %s %s' % (WK, side, p5, p6, p9, a5, a6, a9)
        tnz = '%s.hTnz %s %s %s %s %s' % (WK, side, p7, p8, a7, a8)
        hex_ = ('UREC.W2Sem.hTex_W2 rfl (by decide) rfl rfl hG2_%d rfl rfl hmF_%d hD_%d P (NECK1H.Cell.inBox_mono cont_%d hP.1)'
                % (n, n, n, a))
        L.append('noncomputable def rec_%d : NECK1H.Cell.CellRec2 %s inBase :=' % (n, LAY))
        L.append('  UREC.W2Rec.w2rec %s.CS %s.HS KU_%d tU_%d KF_%d tF_%d hmF_%d (fun P hP => hP.2.1)' % (lm, lm, n, n, n, n, n))
        L.append('    (fun P hP => %s)' % hex_)
        L.append('    (%s)' % kill)
        L.append('    (%s)' % dom)
        L.append('    (%s)' % tnz)
        L.append('')
    L.append('noncomputable def recs : List (NECK1H.Cell.CellRec2 %s inBase) := [%s]' % (
        LAY, ', '.join('rec_%d' % n for n in range(len(lvs)) if not is_w2r(lvs[n]))))
    L += ['', 'end %s' % mod, ''] + ['#print axioms %s.rec_%d' % (mod, n) for n in range(len(lvs))]
    path = os.path.join(sroot, *mod.split('.')) + '.lean'
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w') as f:
        f.write('\n'.join(L) + '\n')
    print('WROTE %s: %d W2 records' % (path, len(lvs)), flush=True)

def main():
    args = sys.argv[1:]
    DROP = '--drop-uncovered' in args
    PLAN = '--plan-only' in args
    NOSAMEU = '--no-sameu' in args
    CUTS = '--cuts' in args
    DRY = '--dry' in args
    DEGKEY = '--degkey' in args
    DEGX = '--degx' in args
    SESBLK = '--sesblk' in args
    assert DEGKEY or not SESBLK, '--sesblk needs --degkey'
    assert DEGKEY or not DEGX, '--degx needs --degkey'

    assert SESBLK or not DEGX, 'v11f --degx needs --sesblk'
    SESW2 = '--sesw2' in args
    NTUNION = '--ntunion' in args
    NTGROUPS = '--ntgroups' in args
    RECNB = '--recnb' in args
    assert not NTGROUPS or NTUNION, 'v11j --ntgroups needs --ntunion'
    GBLOCKS = None
    GREG = None
    gapb = []
    assert not (NTUNION and DROP), 'v11i --ntunion does not take --drop-uncovered'
    CERTPAIRS = int(os.environ.get('CERTPAIRS', '700'))
    COVCH = int(os.environ.get('COVCH', '10'))
    assert SESBLK or not SESW2, 'v11g --sesw2 needs --sesblk'
    args = [x for x in args if x not in ('--dry', '--degkey', '--degx', '--sesblk', '--sesw2', '--ntunion', '--ntgroups', '--recnb')]
    args = [x for x in args if x != '--cuts']
    args = [x for x in args if x != '--no-sameu']
    args = [x for x in args if x != '--plan-only']
    args = [x for x in args if x != '--drop-uncovered']
    opts = {'--chunk': '6', '--maxdepth': '20'}
    pos = []
    i = 0
    while i < len(args):
        if args[i] in opts:
            opts[args[i]] = args[i + 1]
            i += 2
        else:
            pos.append(args[i])
            i += 1
    nlgen, specf, leafsrc, sroot, od = pos[:5]
    assert CUTS, 'gen v9 requires --cuts'
    CHN, MAXD = int(opts['--chunk']), int(opts['--maxdepth'])
    sys.set_int_max_str_digits(0)
    sys.path.insert(0, os.path.join(nlgen, 'ptmlib'))
    sys.path.insert(0, nlgen)
    import ptmc1_base_v1 as B
    import ptmc1_rb_v1 as RB
    import ptmc1_rb_v2 as RB2
    import ptmc1_rb_v5 as RB5
    import ptmc1_emit_v5 as E5
    import ln_ptm_v2 as LN
    import ln_split_v1 as SP
    import ln_cellglue_gen_v2 as G2
    import ln_cellglue_gen_v3 as G3
    import ln_cellglue_gen_v5 as G5
    import ln_cellu_gen_v5 as CU
    import ncell_v6 as NC

    os.makedirs(od, exist_ok=True)
    ly = B.Lay(3, 9, SC, 256)

    RT, region, kinds, leaves = None, None, KMOD, []
    pkw, pkn = {}, {}
    with open(specf) as f:
        for line in f:
            if not line.strip() or line.startswith('#'):
                continue
            w = line.rstrip('\n').split('\t')
            if w[0] == 'REGION':
                RT = w[1]
                region = ([int(x) for x in w[2].split(',')], [int(x) for x in w[3].split(',')])
            elif w[0] == 'KINDS':
                kinds = w[1]
                globals()['W2RKINDS'] = kinds
            elif w[0] == 'LEAF':
                mod, fns, iF, jU, ch, cls, path_, lcs, lhs, atoms = w[1:11]
                gbox = ([int(x) for x in lcs.split(',')], [int(x) for x in lhs.split(',')])
                if ch == 'C5Lp':
                    assert region is not None and NTUNION, 'C5Lp records need --ntunion (tiles + union leaves)'
                    lnh = ln_hull_tile_c5l(gbox, region)
                    if lnh is not None:
                        leaves.append(dict(mod=mod, fns=fns, iF=int(iF), jU=int(jU), chart=ch, lab=cls, path=path_,
                                           box=lnh, gbox=gbox, pp=-3, tile=True, atoms=atoms))
                    continue
                if ch == 'Z4trp':

                    assert region is not None, 'REGION line must come before Z4trp LEAF rows'
                    if NTUNION:
                        lnh = ln_hull_tile_tr(gbox, region)
                        if lnh is not None:
                            leaves.append(dict(mod=mod, fns=fns, iF=int(iF), jU=int(jU), chart=ch, lab=cls, path=path_,
                                               box=lnh, gbox=gbox, pp=-2, tile=True, atoms=atoms))
                        continue
                    for vk, rb in enumerate(tr_rect_boxes(gbox, region)):
                        leaves.append(dict(mod=mod, fns=fns, iF=int(iF), jU=int(jU), chart=ch, lab=cls, path=path_,
                                           box=rb, gbox=gbox, pp=-2, vk=vk, atoms=atoms))
                    continue
                if ch in ('NTep', 'NSep') and NTUNION:

                    assert region is not None, 'REGION line must come before NTep LEAF rows'
                    lnh = ln_hull_tile(gbox, region)
                    if lnh is not None:
                        leaves.append(dict(mod=mod, fns=fns, iF=int(iF), jU=int(jU), chart=ch, lab=cls, path=path_,
                                           box=lnh, gbox=gbox, pp=-1, tile=True, atoms=atoms))
                    continue
                if ch in ('NTep', 'NSep'):

                    assert region is not None, 'REGION line must come before NTep LEAF rows'
                    for vk, rb in enumerate(nt_rect_boxes(gbox, region)):
                        leaves.append(dict(mod=mod, fns=fns, iF=int(iF), jU=int(jU), chart=ch, lab=cls, path=path_,
                                           box=rb, gbox=gbox, pp=-1, vk=vk, atoms=atoms))
                    continue
                pp = PINPOW.get(ch, 1)
                ebox = pin_e_box(gbox, pp)
                if ebox is None:
                    continue
                leaves.append(dict(mod=mod, fns=fns, iF=int(iF), jU=int(jU), chart=ch, lab=cls, path=path_,
                                   box=ebox, gbox=gbox, pp=pp, atoms=atoms))
            elif w[0] == 'PKLEAF':

                pmod, pheavy, pthm, ch, cls, path_, lcs, lhs, atoms, pcsn, phsn, ptU, ptF, pKU, pKF, pjson = w[1:17]
                if ch in ('NTepH', 'NTH'):
                    ch = 'NTep'
                assert region is not None and RT is not None, 'REGION line must come before PKLEAF rows'
                gbox = ([int(x) for x in lcs.split(',')], [int(x) for x in lhs.split(',')])
                bns_ = pcsn.rsplit('.', 1)[0] if pcsn.endswith('.cs') else pmod + '_' + pcsn
                wmod = NSPKG + '.%s.PK.%s' % (RT, re.sub(r'[^A-Za-z0-9]', '_', bns_))
                if wmod in pkw:
                    assert pkw[wmod] == (pmod, pheavy, pcsn, phsn), ('two boxes under one wrapper', wmod)
                pkw[wmod] = (pmod, pheavy, pcsn, phsn)
                pkn[wmod] = pkn.get(wmod, 0) + 1
                pk = dict(light=pmod, heavy=pheavy, thm=pthm, csn=pcsn, hsn=phsn, tU=ptU, tF=ptF, KU=pKU, KF=pKF, json=pjson)
                if ch == 'Z4trp' and NTUNION:
                    lnh = ln_hull_tile_tr(gbox, region)
                    if lnh is not None:
                        leaves.append(dict(mod=wmod, fns='', iF=pkn[wmod], jU=0, chart=ch, lab=cls, path=path_,
                                           box=lnh, gbox=gbox, pp=-2, tile=True, atoms=atoms, pk=pk))
                elif ch == 'Z4trp':
                    for vk, rb in enumerate(tr_rect_boxes(gbox, region)):
                        leaves.append(dict(mod=wmod, fns='', iF=pkn[wmod], jU=0, chart=ch, lab=cls, path=path_,
                                           box=rb, gbox=gbox, pp=-2, vk=vk, atoms=atoms, pk=pk))
                elif NTUNION:
                    lnh = ln_hull_tile(gbox, region)
                    if lnh is not None:
                        leaves.append(dict(mod=wmod, fns='', iF=pkn[wmod], jU=0, chart=ch, lab=cls, path=path_,
                                           box=lnh, gbox=gbox, pp=-1, tile=True, atoms=atoms, pk=pk))
                else:
                    for vk, rb in enumerate(nt_rect_boxes(gbox, region)):
                        leaves.append(dict(mod=wmod, fns='', iF=pkn[wmod], jU=0, chart=ch, lab=cls, path=path_,
                                           box=rb, gbox=gbox, pp=-1, vk=vk, atoms=atoms, pk=pk))
            elif w[0] == 'PAIR':
                lab, recns, hullns, gluens, certns, pcs, phs = w[1:8]
                pbox = ([int(x) for x in pcs.split(',')], [int(x) for x in phs.split(',')])
                leaves.append(dict(mod=recns, fns='', iF=0, jU=0, chart='PAIR', lab=lab, path='-', hull=hullns, glue=gluens,
                                   cert=certns, box=pbox, gbox=pbox, pp=1, atoms=''))
    assert RT and re.match(r'^[A-Za-z][A-Za-z0-9]*$', RT) and region is not None

    nEd = sum(1 for l in leaves if l['chart'] == 'EDIVS')
    for l in leaves:
        if l['chart'] == 'EDIVS':
            l['chart'] = 'E'
            l['edivs'] = True
    for l in leaves:
        assert l['chart'] in GROUP, 'chart %s not handled' % l['chart']
    summ = open(os.path.join(od, '%s_SUMMARY.txt' % RT), 'w')

    def say(s):
        print(s, flush=True)
        summ.write(s + '\n')
        summ.flush()
    outd = os.path.join(sroot, NSPKG, RT)
    os.makedirs(os.path.join(outd, 'B'), exist_ok=True)
    NS = NSPKG + '.%s' % RT
    labels = sorted(set(l['lab'] for l in leaves))
    K = len(labels)
    cidx = {lab: n for n, lab in enumerate(labels)}
    say('region %s CS %s HS %s: %d leaf records, %d classes' % (RT, region[0], region[1], len(leaves), K))
    leaves = [l for l in leaves if overlap(l['box'], region)]

    recs = []
    rkey = {}

    def own_tube(key, lab, l):

        if recs[rkey[key]]['cls'] != cidx[lab]:
            raise SystemExit('STOP: classes %s and %s share tube %d of leaf %s' % (recs[rkey[key]]['leaf']['lab'], lab, l['iF'], l['mod']))

    def tree(box, ls_c, depth):
        inside = [l for l in ls_c if contains(l['box'], box)]
        if inside:
            l = min(inside, key=lambda x: (sum(x['box'][1]), x['mod'], x['iF']))
            key = (l['mod'], l['iF'], tuple(box[0]), tuple(box[1]), l.get('vk', 0))
            if key not in rkey:
                rkey[key] = len(recs)
                recs.append(dict(leaf=l, base=box, cls=cidx[l['lab']]))
            own_tube(key, l['lab'], l)
            return ('lf', rkey[key])
        cand = [l for l in ls_c if overlap(l['box'], box)]
        if not cand or depth >= MAXD:
            return None
        best = None
        for a in range(3):
            if box[1][a] % 2:
                continue
            thin = min(l['box'][1][a] for l in cand)
            if thin < box[1][a]:
                r = box[1][a] / thin
                if best is None or r > best[0]:
                    best = (r, a)
        if best is None:
            return None
        a = best[1]
        lo, hi = half(box, a)
        tl, th = tree(lo, ls_c, depth + 1), tree(hi, ls_c, depth + 1)
        if tl is None or th is None:
            return None
        return ('sp', a, tl, th)

    def leaf_base(l):
        cs, hs = [], []
        for k in range(3):
            llo, lhi = l['box'][0][k] - l['box'][1][k], l['box'][0][k] + l['box'][1][k]
            rlo, rhi = region[0][k] - region[1][k], region[0][k] + region[1][k]
            lo, hi = max(llo, rlo), min(lhi, rhi)
            if (lo + hi) % 2:
                if hi < lhi:
                    hi += 1
                elif lo > llo:
                    lo -= 1
                else:
                    raise SystemExit('leaf %s / %d: no integer-centred base inside the leaf box' % (l['mod'], l['iF']))
            cs.append((lo + hi) // 2)
            hs.append((hi - lo) // 2)
        return (cs, hs)

    def tree_cut(node, ls_c, depth):
        lo_ = [node[0][k] - node[1][k] for k in range(3)]
        hi_ = [node[0][k] + node[1][k] for k in range(3)]

        def dbox(l):
            return [(2 * (l['box'][0][k] - l['box'][1][k]), 2 * (l['box'][0][k] + l['box'][1][k])) for k in range(3)]
        inside = [l for l in ls_c if all(dbox(l)[k][0] <= lo_[k] and hi_[k] <= dbox(l)[k][1] for k in range(3))]
        if inside:
            l = min(inside, key=lambda x: (sum(x['box'][1]), x['mod'], x['iF']))
            key = (l['mod'], l['iF'], 'leafbase', l.get('vk', 0))
            if key not in rkey:
                rkey[key] = len(recs)
                recs.append(dict(leaf=l, base=leaf_base(l), cls=cidx[l['lab']]))
            own_tube(key, l['lab'], l)
            return ('lf', rkey[key])
        cand = [l for l in ls_c if all(dbox(l)[k][0] <= hi_[k] and lo_[k] <= dbox(l)[k][1] for k in range(3))]
        if not cand or depth >= MAXD:
            return None
        best = None
        for k in range(3):
            for l in cand:
                for x in dbox(l)[k]:
                    if lo_[k] < x < hi_[k]:
                        w = min(x - lo_[k], hi_[k] - x)
                        if best is None or w > best[0]:
                            best = (w, k, x)
        if best is None:
            return None
        _, k, x = best
        a, ha, b, hb = (lo_[k] + x) // 2, (x - lo_[k]) // 2, (x + hi_[k]) // 2, (hi_[k] - x) // 2
        nlo = ([node[0][j] if j != k else a for j in range(3)], [node[1][j] if j != k else ha for j in range(3)])
        nhi = ([node[0][j] if j != k else b for j in range(3)], [node[1][j] if j != k else hb for j in range(3)])
        tl, th = tree_cut(nlo, cand, depth + 1), tree_cut(nhi, cand, depth + 1)
        if tl is None or th is None:
            return None
        return ('cut', k, a, ha, b, hb, tl, th)
    if CUTS:
        tree = (lambda box, ls_c, depth: tree_cut(([2 * c for c in box[0]], [2 * h for h in box[1]]), ls_c, depth))
    trees = {}
    bad = []
    unions = {}
    for lab in labels:
        ls_lab = [l for l in leaves if l['lab'] == lab]
        if NTUNION and NTGROUPS and ls_lab and all(l.get('tile') for l in ls_lab) and any(l['pp'] in (-2, -3) for l in ls_lab):
            raise SystemExit('tru: TR tiles (chart Z4trp) need a run with --ntunion and WITHOUT --ntgroups')
        if NTUNION and NTGROUPS and ls_lab and all(l.get('tile') for l in ls_lab):

            if GREG is None:
                GREG = nt_region_gbox(region)
                GBLOCKS = nt_blocks(GREG)
                say('v11j: region NT box G = e [%s, %s] x s [%s, %s] x v [%s, %s]; %d blocks' % (
                    f96(GREG[0][0] - GREG[1][0]), f96(GREG[0][0] + GREG[1][0]), f96(GREG[0][1] - GREG[1][1]), f96(GREG[0][1] + GREG[1][1]),
                    f96(GREG[0][2] - GREG[1][2]), f96(GREG[0][2] + GREG[1][2]), len(GBLOCKS)))
            tb = [(list(l['gbox'][0]), list(l['gbox'][1])) for l in ls_lab]
            gl = []
            fail_b = []
            for bi, Bb in enumerate(GBLOCKS):
                cand = [a for a in range(len(tb)) if box_pos_overlap(tb[a], Bb)]
                tt = box_cut_tree(dblbox(Bb), tb, cand)
                if tt is None:
                    fail_b.append(bi)
                    continue
                used = sorted(cut_tree_used(tt, set()))
                mp = {a: i for i, a in enumerate(used)}
                trs = []
                for a in used:
                    l = ls_lab[a]
                    key = (l['mod'], l['iF'], 'tile')
                    if key not in rkey:
                        rkey[key] = len(recs)
                        recs.append(dict(leaf=l, base=leaf_base(l), cls=cidx[lab], tile=True))
                    own_tube(key, lab, l)
                    trs.append(rkey[key])
                lnb = ln_hull_tile(Bb, region)
                gid = len(unions)
                unions[gid] = dict(cls=cidx[lab], bi=bi, G=Bb, LN=(lnb if lnb is not None else (list(region[0]), list(region[1]))),
                                   lnreg=lnb is None, tree=cut_tree_remap(tt, mp), trec=trs)
                gl.append(gid)
            if fail_b:
                gapb.append((lab, fail_b))
                bad.append(lab)
                trees[cidx[lab]] = None
                continue
            ct = box_cut_tree(dblbox(GREG), [unions[g]['G'] for g in gl])
            assert ct is not None, ('v11j: the blocks do not cover G', lab)
            trees[cidx[lab]] = ('pin', gl, ct)
            continue
        if NTUNION and ls_lab and all(l.get('tile') for l in ls_lab):

            pin_ = {-2: 'tr', -3: 'c5l'}.get(ls_lab[0]['pp'])
            assert all({-2: 'tr', -3: 'c5l'}.get(l['pp']) == pin_ for l in ls_lab), ('tru: tiles of two pin systems in one class', lab)
            trU_ = pin_ is not None
            Gb = tr_region_gbox(region) if pin_ == 'tr' else (c5l_region_gbox(region) if pin_ == 'c5l' else nt_region_gbox(region))
            tb = [(list(l['gbox'][0]), list(l['gbox'][1])) for l in ls_lab]
            tt = box_cut_tree(dblbox(Gb), tb) if trU_ else tile_cov_tree(Gb, tb)
            if tt is None:
                bad.append(lab)
                trees[cidx[lab]] = None
                continue
            used = sorted((cut_tree_used if trU_ else tile_tree_used)(tt, set()))
            mp = {a: i for i, a in enumerate(used)}
            trs = []
            for a in used:
                l = ls_lab[a]
                key = (l['mod'], l['iF'], 'tile')
                if key not in rkey:
                    rkey[key] = len(recs)
                    recs.append(dict(leaf=l, base=leaf_base(l), cls=cidx[lab], tile=True))
                own_tube(key, lab, l)
                trs.append(rkey[key])
            unions[cidx[lab]] = dict(G=Gb, tree=(cut_tree_remap if trU_ else tile_tree_remap)(tt, mp), trec=trs, tr=trU_, pin=pin_)
            trees[cidx[lab]] = ('union', cidx[lab])
            continue
        t = tree(region, ls_lab, 0)
        if t is None:
            bad.append(lab)
        trees[cidx[lab]] = t
    if bad and DROP:
        say('DROPPED (do not cover the whole region): %s' % ' '.join(bad))
        labels = [lab for lab in labels if lab not in bad]
        K = len(labels)
        cidx = {lab: n for n, lab in enumerate(labels)}
        recs.clear()
        rkey.clear()
        trees = {}
        for lab in labels:
            trees[cidx[lab]] = tree(region, [l for l in leaves if l['lab'] == lab], 0)
        bad = []
    if bad:
        if gapb:
            with open(os.path.join(od, '%s_NTGAPS.tsv' % RT), 'w') as f_:
                for lab_, bl_ in gapb:
                    for bi_ in bl_:
                        B_ = GBLOCKS[bi_]
                        f_.write('%s\t%d\t%s\t%s\t%s\t%s\n' % (lab_, bi_, f96(B_[0][1] - B_[1][1]), f96(B_[0][1] + B_[1][1]),
                                                            f96(B_[0][2] - B_[1][2]), f96(B_[0][2] + B_[1][2])))
            say('v11j: NT classes not covering blocks (class: blocks): %s (table %s_NTGAPS.tsv: class, block, s lo, s hi, v lo, v hi)' % (
                ' '.join('%s:%s' % (lab_, ','.join(str(b_) for b_ in bl_)) for lab_, bl_ in gapb), RT))
        if os.environ.get('RELABELDUMP'):
            say('RELABELDUMP: classes not covering the region kept for the key-disc dump only: %s' % ' '.join(bad))
            for lab_ in bad:
                trees[cidx[lab_]] = ('none',)
        else:
            say('STOP: classes not covering the region: %s' % ' '.join(bad))
            sys.exit(3)
    nrec = len(recs)
    say('coverage trees: %d records (%d single-leaf classes)' % (
        nrec, sum(1 for t in trees.values() if t[0] == 'lf')))

    def tree_lean(t):
        if t[0] == 'lf':
            return '.lf %d' % t[1]
        if t[0] == 'cut':
            return '.cut %d (%d) %d (%d) %d (%s) (%s)' % (t[1], t[2], t[3], t[4], t[5], tree_lean(t[6]), tree_lean(t[7]))
        return '.sp %d (%s) (%s)' % (t[1], tree_lean(t[2]), tree_lean(t[3]))

    bases = []
    bidx = {}
    for r in recs:
        kb = (tuple(r['base'][0]), tuple(r['base'][1]))
        if kb not in bidx:
            bidx[kb] = len(bases)
            bases.append(r['base'])
        r['g'] = bidx[kb]
    chunks = []

    def rkind(r):
        ch = r['leaf']['chart']
        if ch == 'PAIR':
            return 'p'
        if ch == 'W2':
            return 'w'
        if ch in CRN_CHARTS:
            return 'k'
        return 'g'
    for g in range(len(bases)):
        for pre in ('g', 'w', 'p', 'k'):
            rs = [n for n, r in enumerate(recs) if r['g'] == g and rkind(r) == pre]
            for c in range(0, len(rs), CHN):
                chunks.append(('%s%dc%d' % (pre, g, c // CHN), g, rs[c:c + CHN]))
    for nm, g, rs in chunks:
        for loc, n in enumerate(rs):
            recs[n]['nm'], recs[n]['loc'] = nm, loc
    kopen, kmap = NC.parse_kinds(kinds)
    for nm, g, rs in chunks:
        if nm[0] == 'w':
            if not DRY:
                emit_w2_module(NC, '%s.R%s' % (NS, nm), kopen, kmap, bases[g], [recs[n]['leaf'] for n in rs], sroot)
            continue
        if nm[0] in ('p', 'k'):
            continue
        lv, lidx, rows = [], {}, []
        for n in rs:
            l = recs[n]['leaf']
            if l['mod'] not in lidx:
                lidx[l['mod']] = len(lv)
                lv.append({'module': l['mod'], 'facts': l['fns']})
            rows.append({'leaf': lidx[l['mod']], 'i': l['iF'], 'j': l['jU'], 'chart': l['chart'], 'atoms': l['atoms'],
                         'class': l['lab'], 'path': l['path']})
        spec = {'module': '%s.R%s' % (NS, nm), 'kinds': kopen, 'kmap': kmap, 'cs': list(bases[g][0]),
                'hs': list(bases[g][1]), 'imports': [], 'leaves': lv, 'recs': rows, 'count': len(rows)}
        if not DRY:
            NC.emit_module(spec, sroot)
    with open(os.path.join(od, '%s_RECORDS.tsv' % RT), 'w') as f:
        f.write('n\tcls\tlabel\tmodule\ti_F\tj_U\tchart\tchunk\tloc\tbaseCS\tbaseHS\n')
        for n, r in enumerate(recs):
            l = r['leaf']
            f.write('%d\t%d\t%s\t%s\t%d\t%d\t%s\t%s\t%d\t%s\t%s\n' % (n, r['cls'], l['lab'], l['mod'], l['iF'], l['jU'],
                                                                l['chart'], r['nm'], r['loc'], ','.join(map(str, r['base'][0])),
                                                                ','.join(map(str, r['base'][1]))))
    if PLAN:
        say('PLAN ONLY: %d records, %d chunks, %d bases, %d classes' % (nrec, len(chunks), len(bases), K))
        summ.close()
        return

    roots = [x for x in leafsrc.split(':') if x]
    tsc = {}
    rdc = {}

    def pair_src(ns):

        rel = os.path.join(*ns.split('.')) + 'V1.lean'
        for rt in roots:
            p = os.path.join(rt, rel)
            if os.path.exists(p):
                return open(p).read()
        say('STOP: pair module %sV1 not found under %s' % (ns, roots))
        sys.exit(3)

    def pair_lit(src, name):
        pat = re.compile(r'^noncomputable def %s : [^:]+ := (.*)$' % re.escape(name))
        for line in src.splitlines():
            m = pat.match(line)
            if m:
                s = re.sub(r'nathex% "([0-9a-f]+)"', lambda mm: str(int(mm.group(1), 16)), m.group(1))
                s = re.sub(r'nat_lit (\d+)', r'\1', s)
                for _ in range(4):
                    s = re.sub(r'\((\d+)\)', r'\1', s)
                s = s.replace('⟨', '[').replace('⟩', ']')
                v = ast.literal_eval(s)
                return {'kind': v[0], 'cen': [tuple(p) for p in v[1]], 'rad': list(v[2]),
                        'Y': [[tuple(p) for p in row] for row in v[3]], 'seed': [tuple(p) for p in v[4]], 'atoms': list(v[5]),
                        'keys': [tuple(k) for k in v[6]]}
        say('STOP: no def %s in a pair source' % name)
        sys.exit(3)

    pkjc = {}

    def pk_json(pk):

        import json as json_
        if pk['json'] not in pkjc:
            with open(pk['json']) as f_:
                pkjc[pk['json']] = json_.load(f_)
        d_ = pkjc[pk['json']]
        return (d_['records'][pk['thm']] if 'records' in d_ else d_), d_

    def pk_tube(t_, top_):

        if 'cen' in t_:
            cen = [tuple(int(v_) for v_ in x) for x in t_['cen']]
        else:
            D_ = 2 * ly.d + 1
            assert top_.get('layout', LAY) == LAY, ('PK JSON layout', top_.get('layout'))
            assert int(top_.get('slot_bits', ly.s)) == ly.s and int(top_.get('base', D_)) == D_, 'PK JSON slot / base'
            idx = [int(m[0]) + D_ * int(m[1]) + D_ * D_ * int(m[2]) for m in top_['monos']]
            cen = []
            for re_, im_ in t_['cen_coeffs']:
                assert len(re_) == len(idx) and len(im_) == len(idx), 'PK JSON coefficient count'
                cen.append((LN.from_coeffs(ly, {i_: int(c_) for i_, c_ in zip(idx, re_) if int(c_)}),
                            LN.from_coeffs(ly, {i_: int(c_) for i_, c_ in zip(idx, im_) if int(c_)})))
        return {'cen': cen, 'rad': [int(x) for x in t_['rad']]}

    def rd_of(l):
        key = (l['mod'], l['iF'], l['jU'])
        if key not in rdc:
            if l['chart'] == 'PAIR':
                dU = RB2.dec_tube(ly, pair_lit(pair_src(l['mod']), 'RU'))
                dH = RB2.dec_tube(ly, pair_lit(pair_src(l['hull']), 'RH'))
                Fb = [G2.base(ly, dH['cen'][k], dH['rad'][k]) for k in range(4)]
                Ub = G2.base(ly, dU['cen'][0], dU['rad'][0])
                rdc[key] = (None, Fb, Ub, dU)
                return rdc[key]
            if l.get('pk'):
                e_, top_ = pk_json(l['pk'])
                dF, dU = pk_tube(e_['tF'], top_), pk_tube(e_['tU'], top_)
                Fb = [G2.base(ly, dF['cen'][k], dF['rad'][k]) for k in range(len(dF['cen']))]
                Ub = G2.base(ly, dU['cen'][0], dU['rad'][0])
                rdc[key] = (G5.TAGS.get(l['chart']), Fb, Ub, dU)
                return rdc[key]
            ts = load_leaf_ts(roots, l['mod'], tsc)
            dF, dU = RB5.dec_tubeS(ly, ts[l['iF']]), RB5.dec_tubeS(ly, ts[l['jU']])
            Fb = [G2.base(ly, dF['cen'][k], dF['rad'][k]) for k in range(len(dF['cen']))]
            Ub = G2.base(ly, dU['cen'][0], dU['rad'][0])
            rdc[key] = (G5.TAGS.get(l['chart']), Fb, Ub, dU)
        return rdc[key]

    def kmod_of(mod):
        if kmap:
            full = sorted((k for k in kmap if '.' in k and mod.startswith(k)), key=len, reverse=True)
            if full:
                return kmap[full[0]]
            pre = re.match(r'[A-Za-z]+', mod.split('.')[-1]).group(0)
            return kmap[pre]
        return kopen
    short = G3.short
    bmod = {}
    used = {}
    for r in recs:
        l = r['leaf']
        if l['chart'] == 'PAIR' or l['chart'] in CRN_CHARTS:
            continue
        used.setdefault(l['mod'], {})[l['iF']] = l['jU']
    for mod in sorted(used):
        bm = '%s.B.%s' % (NS, short(mod))
        bmod[mod] = bm
        km = kmod_of(mod)
        L = ['import NECK1.CellGlueV3', 'import %s' % mod, 'import %s' % km, '', 'set_option maxRecDepth 100000', '',
             '/-! # %s (dapT1b1; py/gen_urec_region_v1.py, neckLean1 v5 B text): record data and recB facts of leaf %s -/'
             % (bm, mod), '', 'namespace %s' % bm, '', 'open PTM PTMCore1 NECK1.CellGlue3 %s' % km, '']
        for iF in sorted(used[mod]):
            l = next(r['leaf'] for r in recs if r['leaf']['mod'] == mod and r['leaf']['iF'] == iF)
            t, Fb, Ub, dU = rd_of(l)
            if t is None:
                continue
            fs = ', '.join('(%d, %d, %d)' % x for x in Fb)
            L.append('noncomputable def rd_%d : RD := ⟨%d, [%s], (%d, %d, %d)⟩' % (iF, t, fs, Ub[0], Ub[1], Ub[2]))
            L.append('theorem b_%d : recB %s (KT.getD (%s.TS.getD %d default).kind default) (decTubeS %s (%s.TS.getD %d default)) '
                     '(decTubeS %s (%s.TS.getD %d default)) rd_%d = true := by decide +kernel'
                     % (iF, LAY, mod, iF, LAY, mod, used[mod][iF], LAY, mod, iF, iF))
        jus = sorted(set(used[mod].values()))
        assert len(jus) == 1, 'leaf %s: several U records %s' % (mod, jus)
        for k in range(2):
            L.append('theorem mku_%d : (mk %s ((decTubeS %s (%s.TS.getD %d default)).cen.getD %d (0, 0)).1 ((decTubeS %s '
                     '(%s.TS.getD %d default)).cen.getD %d (0, 0)).2).2 = true := by decide +kernel'
                     % (k, LAY, LAY, mod, jus[0], k, LAY, mod, jus[0], k))
        L += ['', 'end %s' % bm]
        if not DRY:
            with open(os.path.join(outd, 'B', '%s.lean' % short(mod)), 'w') as f:
                f.write('\n'.join(L) + '\n')
    say('B modules %d' % len(bmod))

    ezf = []

    def encW2(iv, Fd):

        dE2 = G2.dmul(G2.dE(iv), G2.dE(iv))
        ivb = iv[0] >= 0 and iv[2] >= 0
        return [G2.dmul(dE2, Fd[0]), G2.dmul(dE2, Fd[1]), G2.dmul(dE2, Fd[2]), G2.dmul(dE2, Fd[3]),
                G2.dmul(G2.dG(iv), G2.dmul(dE2, Fd[0])) if ivb else None]

    def encE(iv, Fd):
        e = G2.dE(iv)
        dy = G2.dmul(e, Fd[0])
        ivb = iv[0] >= 0 and iv[2] >= 0
        return [dy, G2.dmul(e, Fd[1]), G2.dmul(e, Fd[2]), G2.dmul(e, Fd[3]),
                G2.dmul(G2.dG(iv), dy) if ivb else None]

    def encH1(iv, Fd):
        e = G2.dE(iv)
        ie = G5.invO(e)
        ivb = iv[0] >= 0 and iv[2] >= 0
        o0 = G2.dmul(ie, Fd[0]) if ie is not None else None
        o1 = G2.dmul(ie, Fd[1]) if ie is not None else None
        o4 = G2.dmul(G2.dG(iv), o0) if (o0 is not None and ivb) else None
        return [o0, o1, G2.dmul(e, Fd[2]), G2.dmul(e, Fd[3]), o4]

    def dRealPow(k, iv):
        return G2.ofReal(iv[0] ** k, iv[1] ** k)

    def dGk(k, iv):
        return G2.ofReal((iv[0] ** k * iv[2]) ** 3, (iv[1] ** k * iv[3]) ** 3)

    def encC5h(iv, Fd):
        if not (iv[0] >= 0 and iv[2] >= 0):
            return [None] * 5
        g3 = dRealPow(3, iv)
        dy = G2.dmul(g3, Fd[0])
        return [dy, G2.dmul(g3, Fd[1]), G2.dmul(g3, Fd[2]), G2.dmul(g3, Fd[3]), G2.dmul(dGk(2, iv), dy)]

    def encC5rp(iv, Fd):
        if not (iv[0] >= 0 and iv[2] >= 0):
            return [None] * 5
        g8, g14 = dRealPow(8, iv), dRealPow(14, iv)
        dy = G2.dmul(g8, Fd[0])
        dx = G2.dadd(dy, G2.dmul(g14, Fd[1]))
        return [dy, dx, G2.dadd(dy, G2.dmul(g14, Fd[2])), G2.dadd(dx, G2.dmul(g14, Fd[3])), G2.dmul(dGk(5, iv), dy)]

    def encC5rm(iv, Fd):
        if not (iv[0] >= 0 and iv[2] >= 0):
            return [None] * 5
        g8, g14 = dRealPow(8, iv), dRealPow(14, iv)
        dy = G2.dmul(g8, Fd[0])
        dx = G2.dadd(dy, G2.dmul(g14, Fd[1]))
        return [dy, dx, G2.dadd(G2.dmul(g14, Fd[2]), G2.dneg(dy)), G2.dadd(G2.dmul(g14, Fd[3]), G2.dneg(dx)),
                G2.dmul(dGk(5, iv), dy)]

    for r in recs:
        cs, hs = r['base']
        l = r['leaf']
        ch = l['chart']
        t, Fb, Ub, dU = rd_of(l)
        if ch == 'HXG':
            assert len(Fb) == 5, ('HXG record needs 5 F discs', l['mod'], l['iF'])
            if not G2.sep(G2.ofBase(*Fb[0]), G2.pt(0, 0)):
                say('STOP: HXG record %s / %d: Xi disc meets 0 (guarded only; use the HXGRec / VE route)' % (l['mod'], l['iF']))
                sys.exit(3)
            if not G2.sep(G2.ofBase(*Ub), G2.pt(0, 0)):
                say('STOP: HXG record %s / %d: z0 disc meets 0 (recB fails)' % (l['mod'], l['iF']))
                sys.exit(3)
            r['gbase'] = (cs, hs)
            Enc = G5.kapEnc4(G2.ivOf(cs, hs), 6, [G2.ofBase(*x) for x in Fb], G2.ofBase(*Ub))
            ezf.append([G5.toZ(D) for D in Enc])
            continue
        if ch in CRN_CHARTS:
            Fd = [G2.ofBase(*x) for x in Fb[:4]]
            if l['pp'] > 1:
                gce, ghe = g_box_for_e_box((cs, hs), l['pp'], l['gbox'])
                r['gbase'] = (gce, ghe)
                ivk = G2.ivOf(gce, ghe)
            else:
                r['gbase'] = (cs, hs)
                ivk = G2.ivOf(cs, hs)
            if ch == 'E':
                Enc = encE(ivk, Fd)
            elif ch == 'H1':
                Enc = encH1(ivk, Fd)
            elif ch in ('C5hp', 'C5hm'):
                Enc = encC5h(ivk, Fd)
            elif ch == 'C5rp':
                Enc = encC5rp(ivk, Fd)
            elif ch == 'C5rm':
                Enc = encC5rm(ivk, Fd)
            elif ch in ('Ses', 'W0'):
                Enc = [None] * 5
            elif ch in ('NTep', 'NSep', 'Z4trp', 'C5Lp'):
                Enc = [None] * 5
            ezf.append([G5.toZ(D) if D is not None else None for D in Enc] + [None] * (NKEY - 5))
            continue
        if t is None:
            Enc = encW2(G2.ivOf(cs, hs), [G2.ofBase(*x) for x in Fb[:4]])
            r['encW2'] = Enc
            ezf.append([G5.toZ(D) for D in Enc] + [None] * (NKEY - 5))
            continue
        Enc = G5.kapEnc4(G2.ivOf(cs, hs), t, [G2.ofBase(*x) for x in Fb], G2.ofBase(*Ub))
        ezf.append([G5.toZ(D) for D in Enc])

    blockF = {}
    for n, r in enumerate(recs):
        l = r['leaf']
        base47 = (ezf[n] + [None] * NKEY)[:NKEY]
        blk = [None] * 42
        if l['chart'] in BLOCK_TAG:
            T = BLOCK_TAG[l['chart']]
            _t, Fall, _u, _d = rd_of(l)
            blockF[n] = (T, Fall)
            for j in range(6):
                i = kcU(T, j)
                if i is not None and i - 2 < len(Fall):
                    blk[6 * T + j] = G5.toZ(G2.ofBase(*Fall[i - 2]))
        ezf[n] = base47 + blk

    NKD = (NKEYU + (12 if SESBLK else 6) + (6 if DEGX else 0)) if DEGKEY else NKEYU
    degArgs = {}
    extd = {n: [None, None] for n in range(len(recs))}
    if DEGKEY:
        assert not any(r['leaf']['chart'] == 'PAIR' for r in recs), 'v11c --degkey: PAIR rows not supported'

        def d_odiv(A, B_):
            I_ = G5.invO(B_)
            return None if I_ is None else G2.dmul(A, I_)

        def d_cub(A):
            ab_ = abs(A[0]) + abs(A[1])
            if ab_ == 0:
                return ab_
            N_ = A[0] * A[0] + A[1] * A[1]
            t1_ = (N_ / ab_ + ab_) / 2
            return (N_ / t1_ + t1_) / 2

        def d_odivT(A, B_):
            I_ = G5.invO(B_)
            if I_ is None:
                return None
            return (A[0] * I_[0] - A[1] * I_[1], A[0] * I_[1] + A[1] * I_[0], d_cub(A) * I_[2] + d_cub(I_) * A[2] + A[2] * I_[2])

        def d_pow(k, iv):
            return G2.ofReal(iv[0] ** k, iv[1] ** k)

        def w0_xy(iv, F0, F1, U, V):

            return G2.dmul(U, F0), G2.dmul(G2.dadd(G2.dmul(G2.pt(0, 1), U), G2.dmul(G2.dG(iv), V)), F1)

        def d_enc(ch, iv, F0, F1, F3, U, F2=None, F4=None, V=None):
            if ch == 'W0':
                DX_, DY_ = w0_xy(iv, F0, F1, U, V)
                return [d_odiv(DY_, DX_), d_odiv(G2.dmul(U, U), G2.dmul(G2.ofReal(iv[2], iv[3]), DY_)), F3] + ([d_odiv(G2.dmul(DX_, F2), DY_), G2.dmul(DX_, F4)] if DEGX else [])
            """python twins of UREC.KeyDeg.degE / degH1 / degW2 / degC5h / degC5rp / degC5rm / degHX; v11e: E / W2 / Ses also
            c13 / x = z4 / z3 and c23 / x = z6 / z3 (positions 92, 93, negC-odd) when F2 / F4 are given"""
            od_ = d_odivT if (TIGHTX and ch in ('Ses', 'C5hp', 'C5hm')) else d_odiv
            ext = [od_(F2, F1), od_(F4, F1)] if (DEGX and F2 is not None and F4 is not None) else []
            if ch == 'NSep':

                E2 = G2.ofReal(iv[0] ** 2, iv[1] ** 2)
                X1 = G2.dadd(F0, G2.dmul(E2, F1))
                extn = ([d_odiv(G2.dadd(F0, G2.dmul(E2, F2)), X1), d_odiv(F4, X1)]
                        if (DEGX and F2 is not None and F4 is not None) else [])
                return [d_odiv(X1, F0), None, d_odiv(G2.dadd(F0, G2.dmul(E2, G2.dadd(F1, F3))), X1)] + extn
            if ch == 'C5Lp':

                Hd = G2.ofReal(iv[0] ** 6 * iv[2] ** 2, iv[1] ** 6 * iv[3] ** 2)
                T2 = G2.ofReal(iv[0] ** 2, iv[1] ** 2)
                X1 = G2.dadd(F0, G2.dmul(Hd, F1))
                extn = ([d_odiv(G2.dadd(F0, G2.dmul(Hd, F2)), X1), d_odiv(F4, X1)]
                        if (DEGX and F2 is not None and F4 is not None) else [])
                return [d_odiv(X1, F0), d_odiv(G2.dmul(T2, G2.dmul(U, U)), X1), d_odiv(G2.dadd(F0, G2.dmul(Hd, G2.dadd(F1, F3))), X1)] + extn
            if ch == 'Z4trp':

                Sd = G2.ofReal(iv[2], iv[3])
                S3 = G2.dmul(Sd, G2.dmul(Sd, Sd))
                X1 = G2.dadd(F0, G2.dmul(S3, F1))
                extn = ([d_odiv(G2.dadd(F0, G2.dmul(S3, F2)), X1), d_odiv(F4, X1)]
                        if (DEGX and F2 is not None and F4 is not None) else [])
                return [d_odiv(X1, F0), d_odiv(G2.dmul(U, U), X1), d_odiv(G2.dadd(F0, G2.dmul(S3, G2.dadd(F1, F3))), X1)] + extn
            if ch == 'NTep':

                E2 = G2.ofReal(iv[0] ** 2, iv[1] ** 2)
                X1 = G2.dadd(F0, G2.dmul(E2, F1))
                extn = ([d_odiv(G2.dadd(F0, G2.dmul(E2, F2)), X1), d_odiv(F4, X1)]
                        if (DEGX and F2 is not None and F4 is not None) else [])
                return [d_odiv(X1, F0), d_odiv(G2.dmul(U, U), X1), d_odiv(G2.dadd(F0, G2.dmul(E2, G2.dadd(F1, F3))), X1)] + extn
            if ch == 'E':
                return [d_odiv(F1, F0), d_odiv(G2.dmul(G2.dE(iv), G2.dmul(U, U)), F1), d_odiv(F3, F1)] + ext
            if ch == 'W2':
                return [d_odiv(F1, F0), d_odiv(G2.dmul(U, U), F1), d_odiv(F3, F1)] + ext
            if ch == 'Ses':
                return [d_odiv(F1, F0), d_odiv(G2.dmul(U, U), G2.dmul(G2.ofReal(iv[2], iv[3]), F1)), d_odiv(F3, F1)] + ext
            if ch == 'H1':
                return [d_odiv(F1, F0), d_odiv(G2.dmul(d_pow(3, iv), G2.dmul(U, U)), F1), d_odiv(G2.dmul(d_pow(2, iv), F3), F1)]
            if ch in ('C5hp', 'C5hm'):
                return [d_odiv(F1, F0), d_odiv(G2.dmul(G2.dE(iv), G2.dmul(U, U)), F1), d_odiv(F3, F1)] + ext
            if ch in ('C5rp', 'C5rm'):
                X1 = G2.dadd(F0, G2.dmul(d_pow(6, iv), F1))
                if ch == 'C5rp':
                    c3 = G2.dadd(F0, G2.dmul(d_pow(6, iv), G2.dadd(F1, F3)))
                else:
                    c3 = G2.dadd(G2.dmul(d_pow(6, iv), F3), G2.dneg(X1))
                return [d_odiv(X1, F0), d_odiv(G2.dmul(d_pow(2, iv), G2.dmul(U, U)), X1), d_odiv(c3, X1)]
            if ch == 'HXG':
                XY = G2.dadd(G2.pt(1, 0), G2.dmul(G2.dG(iv), F1))
                return [XY, d_odiv(G2.dmul(G2.dmul(G2.dG(iv), d_pow(3, iv)), G2.dmul(G2.dmul(U, U), F0)), XY),
                        d_odiv(G2.dmul(G2.dmul(G2.dG(iv), d_pow(2, iv)), G2.dmul(F3, F0)), XY)]
            return [None, None, None]
        ndeg = 0
        for n, r in enumerate(recs):
            l = r['leaf']
            ch = l['chart']
            if ch not in ('E', 'H1', 'W2', 'C5hp', 'C5hm', 'C5rp', 'C5rm', 'HXG', 'Ses', 'NTep', 'NSep', 'Z4trp', 'C5Lp', 'W0'):
                ezf[n] = ezf[n] + [None] * 6
                continue
            _t, Fb_, Ub_, _d = rd_of(l)
            if ch == 'C5Lp':
                r['gbase'] = c5l_image_box(r['base'])
            if ch in ('C5hp', 'C5hm', 'C5rp', 'C5rm', 'C5Lp'):
                ivd = G2.ivOf(*r['gbase'])
            else:
                ivd = G2.ivOf(*r['base'])
            deg = d_enc(ch, ivd, G2.ofBase(*Fb_[0]), G2.ofBase(*Fb_[1]), G2.ofBase(*Fb_[3]), G2.ofBase(*Ub_),
                        G2.ofBase(*Fb_[2]) if len(Fb_) > 4 else None, G2.ofBase(*Fb_[4]) if len(Fb_) > 4 else None,
                        **(dict(V=G2.ofBase(*G2.base(ly, _d['cen'][1], _d['rad'][1]))) if ch == 'W0' else {}))
            degArgs[n] = (ch, Ub_)

            extd[n] = [G5.toZ(D) if D is not None else None for D in deg[3:5]] if len(deg) > 3 else [None, None]
            deg = deg[:3]
            ezf[n] = ezf[n] + [G5.toZ(D) if D is not None else None for D in deg] + [None] * (6 - len(deg))
            ndeg += sum(1 for D in deg if D is not None)
        say('v11c degree-0 block: %d records, %d discs (of %d)' % (len(degArgs), ndeg, 3 * len(degArgs)))
        if SESBLK:

            nses = 0
            nsw2 = 0
            for n, r in enumerate(recs):
                base95 = (ezf[n] + [None] * (NKEYU + 6))[:NKEYU + 6]
                sb = [None] * 6
                if r['leaf']['chart'] == 'Ses':
                    _t, Fall, _u, _d = rd_of(r['leaf'])
                    sb = [G5.toZ(G2.ofBase(*Fall[j])) if j < len(Fall) else None for j in range(6)]
                    nses += 1
                elif r['leaf']['chart'] == 'W0':
                    _t, Fw_, Uw_, dw_ = rd_of(r['leaf'])
                    Fw_ = [G2.ofBase(*x_) for x_ in Fw_[:5]]
                    DX_, DY_ = w0_xy(G2.ivOf(*r['base']), Fw_[0], Fw_[1], G2.ofBase(*Uw_), G2.ofBase(*G2.base(ly, dw_['cen'][1], dw_['rad'][1])))
                    sb = [G5.toZ(D_) for D_ in (DX_, DY_, G2.dmul(DX_, Fw_[2]), G2.dmul(DY_, Fw_[3]), G2.dmul(DX_, G2.dmul(DY_, Fw_[4])))] + [None]
                    nsw2 += 1
                elif r['leaf']['chart'] == 'NSep':

                    _t, FallS, _u, _d = rd_of(r['leaf'])
                    ivs = G2.ivOf(*r['base'])
                    ivg = G2.ivOf(*g_box_pow(r['base'], 3))
                    dG2 = G2.ofReal(ivg[0] ** 2, ivg[1] ** 2)
                    E2s = G2.ofReal(ivs[0] ** 2, ivs[1] ** 2)
                    Fs = [G2.ofBase(*FallS[j]) for j in range(5)]
                    X1s = G2.dadd(Fs[0], G2.dmul(E2s, Fs[1]))
                    vals = [Fs[0], X1s, G2.dadd(Fs[0], G2.dmul(E2s, Fs[2])), G2.dadd(Fs[0], G2.dmul(E2s, G2.dadd(Fs[1], Fs[3]))), Fs[4]]
                    sb = [(G5.toZ(D_) if D_ is not None else None) for D_ in [d_odiv(v_, dG2) for v_ in vals]] + [None]
                    nsw2 += 1
                elif r['leaf']['chart'] == 'Z4trp':

                    _t, FallZ, _u, _d = rd_of(r['leaf'])
                    ivz = G2.ivOf(*r['base'])
                    dSz = G2.ofReal(ivz[2], ivz[3])
                    S3z = G2.dmul(dSz, G2.dmul(dSz, dSz))
                    Fz = [G2.ofBase(*FallZ[j]) for j in range(5)]
                    X1z = G2.dadd(Fz[0], G2.dmul(S3z, Fz[1]))
                    vals = [Fz[0], X1z, G2.dadd(Fz[0], G2.dmul(S3z, Fz[2])), G2.dadd(Fz[0], G2.dmul(S3z, G2.dadd(Fz[1], Fz[3]))), Fz[4]]
                    sb = [(G5.toZ(D_) if D_ is not None else None) for D_ in [d_odiv(v_, dSz) for v_ in vals]] + [None]
                    nsw2 += 1
                elif r['leaf']['chart'] == 'NTep':

                    _t, FallN, _u, _d = rd_of(r['leaf'])
                    ivn = G2.ivOf(*r['base'])
                    dSn = G2.ofReal(ivn[2], ivn[3])
                    E2n = G2.ofReal(ivn[0] ** 2, ivn[1] ** 2)
                    Fq = [G2.ofBase(*FallN[j]) for j in range(5)]
                    X1n = G2.dadd(Fq[0], G2.dmul(E2n, Fq[1]))
                    vals = [Fq[0], X1n, G2.dadd(Fq[0], G2.dmul(E2n, Fq[2])), G2.dadd(Fq[0], G2.dmul(E2n, G2.dadd(Fq[1], Fq[3]))), Fq[4]]
                    sb = [(G5.toZ(D_) if D_ is not None else None) for D_ in [d_odiv(v_, dSn) for v_ in vals]] + [None]
                    nsw2 += 1
                elif SESW2 and r['leaf']['chart'] == 'W2' and n in blockF:

                    _T, FallW = blockF[n]
                    ivw = G2.ivOf(*r['base'])
                    dSw = G2.ofReal(ivw[2], ivw[3])
                    sb = [(G5.toZ(D_) if D_ is not None else None) for D_ in
                          [d_odiv(G2.ofBase(*FallW[j]), dSw) if j < len(FallW) else None for j in range(5)]] + [None]
                    nsw2 += 1
                ezf[n] = base95 + sb
                if DEGX:
                    ezf[n] = ezf[n] + [None, None] + extd[n] + [None, None]
            say('v11e Ses own block (95 .. 100): %d records' % nses)
            if SESW2:
                say('v11g Ses own block from W2 singles (95 .. 99, z_W2 / s): %d records' % nsw2)
            if DEGX:
                say('v11f second degree block (101 .. 106): %d records with discs' % sum(1 for n in range(len(recs)) if any(extd[n])))

    C5KEY = any(r_['leaf']['chart'] == 'C5Lp' for r_ in recs)
    if C5KEY:

        assert DEGX and NKD == 107 and not G2.sgnK(NKD), 'C5Lp needs --degkey --sesblk --degx (component 107)'
        nown_ = 0
        for n_, r_ in enumerate(recs):
            ezf[n_] = (ezf[n_] + [None] * NKD)[:NKD]
            own_ = None
            if r_['leaf']['chart'] == 'C5Lp':
                _t, Fb_, Ub_, _d = rd_of(r_['leaf'])
                iv_ = G2.ivOf(*r_['gbase'])
                Hd_ = G2.ofReal(iv_[0] ** 6 * iv_[2] ** 2, iv_[1] ** 6 * iv_[3] ** 2)
                X1_ = G2.dadd(G2.ofBase(*Fb_[0]), G2.dmul(Hd_, G2.ofBase(*Fb_[1])))
                I_ = G5.invO(X1_)
                if I_ is not None:
                    U_ = G2.ofBase(*Ub_)
                    own_ = G5.toZ(G2.dmul(G2.dmul(U_, U_), I_))
                    nown_ += 1
            ezf[n_].append(own_)
        NKD += 1
        say('c5l: C5Lp own key U^2 / X1 at component %d for %d records' % (NKD - 1, nown_))

    def cert_pairU(E, F):
        m1 = next((m for m in range(NKD) if G5.sepZ(E[m], F[m])), None)
        m2 = next((m for m in range(NKD) if G5.sepZ(E[m], G5.sgnZ(m, F[m]))), None)
        return m1, m2
    if os.environ.get('DUMPEZF'):
        with open(os.environ['DUMPEZF'], 'w') as f_:
            for n_, r_ in enumerate(recs):
                f_.write('%d\t%s\t%s\t%s\t%s\t%s\n' % (n_, r_['leaf']['lab'], r_['leaf']['mod'], 'tile' if r_.get('tile') else 'rec',
                         r_['base'], repr([(m_, ezf[n_][m_]) for m_ in range(NKEYU, NKD) if ezf[n_][m_] is not None])))
        if os.environ.get('RELABELDUMP'):
            say('RELABELDUMP: key discs of %d records written to %s; stop here' % (nrec, os.environ['DUMPEZF']))
            summ.close()
            sys.exit(0)

    cents = [('r', n) for n in range(nrec) if not recs[n].get('tile')] + [('u', c) for c in sorted(unions)]
    uezf = {}
    for c, u in unions.items():
        uezf[c] = [hull_disc([ezf[n][m] for n in u['trec']]) for m in range(NKD)]
    recnb = {}
    if NTGROUPS and RECNB:
        for n in range(nrec):
            if not recs[n].get('tile'):
                recnb[n] = nt_image_box(recs[n]['base'])

    def e_cls(e):
        return recs[e[1]]['cls'] if e[0] == 'r' else (unions[e[1]]['cls'] if NTGROUPS else e[1])

    def e_base(e):
        return recs[e[1]]['base'] if e[0] == 'r' else (unions[e[1]]['LN'] if NTGROUPS else (list(region[0]), list(region[1])))

    def e_nb(e):
        if not NTGROUPS:
            return None
        return recnb.get(e[1]) if e[0] == 'r' else unions[e[1]]['G']

    def e_ezf(e):
        return ezf[e[1]] if e[0] == 'r' else uezf[e[1]]

    def e_lab(e):
        return recs[e[1]]['leaf']['lab'] if e[0] == 'r' else labels[e_cls(e)]
    CL_ = [e_cls(e) for e in cents]
    BA_ = [e_base(e) for e in cents]
    NB_ = [e_nb(e) for e in cents]
    ncr = len(cents)
    rows = [[] for _ in range(ncr)]
    usedc = [set() for _ in range(ncr)]
    fails = []
    npair = 0
    for p in range(ncr):
        for q in range(p + 1, ncr):
            if CL_[p] == CL_[q] or not overlap(BA_[p], BA_[q]):
                continue
            if NB_[p] is not None and NB_[q] is not None and not overlap(NB_[p], NB_[q]):
                continue
            npair += 1
            m1, m2 = cert_pairU(e_ezf(cents[p]), e_ezf(cents[q]))
            if m1 is None or m2 is None:
                fails.append((p, q, m1, m2))
                continue
            rows[p].append((q - p - 1, (m1, m2)))
            usedc[p].update((m1, m2))
            usedc[q].update((m1, m2))
    cez = [[e_ezf(cents[p])[m] if m in usedc[p] else None for m in range(NKD)] for p in range(ncr)]
    for p in range(ncr):
        while cez[p] and cez[p][-1] is None:
            cez[p].pop()
    ez = [[] for _ in range(nrec)]
    tused = {}
    for p, e in enumerate(cents):
        if e[0] == 'r':
            ez[e[1]] = [ezf[e[1]][m] if m in usedc[p] else None for m in range(NKD)]
        else:
            for n in unions[e[1]]['trec']:
                tused.setdefault(n, set()).update(usedc[p])
    for n, us_ in tused.items():
        ez[n] = [ezf[n][m] if m in us_ else None for m in range(NKD)]
    for n in range(nrec):
        while ez[n] and ez[n][-1] is None:
            ez[n].pop()
    uez = {e[1]: cez[p] for p, e in enumerate(cents) if e[0] == 'u'}

    def gz(Lz, m):
        return Lz[m] if m < len(Lz) else None
    for p in range(ncr):
        for off, (m1, m2) in rows[p]:
            q = p + 1 + off
            if not (G5.sepZ(gz(cez[p], m1), gz(cez[q], m1)) and G5.sepZ(gz(cez[p], m2), G5.sgnZ(m2, gz(cez[q], m2)))):
                fails.append((p, q, 'pruned', None))
    say('cross-class overlapping pairs %d, certificate failures %d, used components %d' % (
        npair, len(fails), sum(len(u) for u in usedc)))
    if unions and NTGROUPS:
        ntl_ = [len(u['trec']) for u in unions.values()]
        say('v11j: %d NT union entries (%d blocks, %d NT classes), tiles per entry min %d max %d, %d entries on the region LN box; '
            'record NT boxes %d of %d' % (len(unions), len(GBLOCKS), len(set(u['cls'] for u in unions.values())), min(ntl_), max(ntl_),
                                         sum(1 for u in unions.values() if u['lnreg']), sum(1 for v in recnb.values() if v is not None),
                                         sum(1 for e in cents if e[0] == 'r')))
        with open(os.path.join(od, '%s_GROUPS.tsv' % RT), 'w') as f_:
            for g_, u_ in sorted(unions.items()):
                f_.write('%d\t%s\t%d\t%d\ts[%s,%s]\tv[%s,%s]\t%s\n' % (g_, labels[u_['cls']], u_['bi'], len(u_['trec']),
                    f96(u_['G'][0][1] - u_['G'][1][1]), f96(u_['G'][0][1] + u_['G'][1][1]), f96(u_['G'][0][2] - u_['G'][1][2]),
                    f96(u_['G'][0][2] + u_['G'][1][2]), 'LNREG' if u_['lnreg'] else 'LNHULL'))
    elif unions:
        say('v11i: %d NT union entries, tiles per class: %s' % (len(unions), ' '.join('%s:%d' % (labels[c], len(u['trec'])) for c, u in sorted(unions.items()))))
    if fails:
        with open(os.path.join(od, '%s_CERT_FAIL.tsv' % RT), 'w') as f:
            for (p, q, m1, m2) in fails:
                f.write('%d\t%d\t%s\t%s\t%s\t%s\n' % (p, q, e_lab(cents[p]), e_lab(cents[q]), m1, m2))
        import math as _m

        def _zf(Z):
            s_ = float(2 ** G5.KZ)
            return (Z[0] / s_, Z[1] / s_, Z[2] / s_)
        with open(os.path.join(od, '%s_CERT_DIAG.tsv' % RT), 'w') as f:
            for (p, q, m1, m2) in fails:
                if m1 == 'pruned':
                    continue
                E_, F_ = e_ezf(cents[p]), e_ezf(cents[q])
                both = [m for m in range(NKD) if E_[m] is not None and F_[m] is not None]
                onlyp = [m for m in range(NKD) if E_[m] is not None and F_[m] is None]
                onlyq = [m for m in range(NKD) if E_[m] is None and F_[m] is not None]
                cols = []
                for tag in ('+', 's'):
                    gl = []
                    for m in both:
                        a = _zf(E_[m])
                        b = _zf(F_[m] if tag == '+' else G5.sgnZ(m, F_[m]))
                        rr = a[2] + b[2]
                        d = _m.hypot(a[0] - b[0], a[1] - b[1])
                        gl.append((d / rr if rr > 0 else float('inf'), m, a, b))
                    gl.sort(key=lambda t: -t[0])
                    cols.append(' | '.join('m%d g=%.3g A=(%.4g,%.4g;r%.3g) B=(%.4g,%.4g;r%.3g)' % (m, g, a[0], a[1], a[2], b[0], b[1], b[2])
                                           for g, m, a, b in gl[:4]))
                f.write('%d\t%d\t%s\t%s\tboth=%d onlyA=%s onlyB=%s\t%s\t%s\n' % (
                    p, q, e_lab(cents[p]), e_lab(cents[q]), len(both),
                    ','.join(str(m) for m in onlyp if m >= NKEYU), ','.join(str(m) for m in onlyq if m >= NKEYU), cols[0], cols[1]))
        say('STOP: certificate failures (%s_CERT_FAIL.tsv, diagnostics %s_CERT_DIAG.tsv)' % (RT, RT))
        sys.exit(3)

    ezd = []
    ezs = []
    ezx = []
    ownz_l = []
    for n in range(nrec):
        ownz_l.append(ez[n][NKEYU + 18] if len(ez[n]) > NKEYU + 18 else None)
        d_ = ez[n][NKEYU:NKEYU + 6] if len(ez[n]) > NKEYU else []
        s_ = ez[n][NKEYU + 6:NKEYU + 12] if (SESBLK and len(ez[n]) > NKEYU + 6) else []
        while s_ and s_[-1] is None:
            s_.pop()
        ezs.append(s_)
        x_ = ez[n][NKEYU + 12:NKEYU + 18] if (DEGX and len(ez[n]) > NKEYU + 12) else []
        while x_ and x_[-1] is None:
            x_.pop()
        ezx.append(x_)
        while d_ and d_[-1] is None:
            d_.pop()
        ezd.append(d_)
        ez[n] = ez[n][:NKEYU]
    if DEGKEY:
        say('v11c: %d records use degree-0 components' % sum(1 for d_ in ezd if d_))
    if SESBLK:
        say('v11e: %d records use Ses own-block components' % sum(1 for s_ in ezs if s_))

    ezb = []
    for n in range(nrec):
        b = ez[n][NKEY:NKEYU] if len(ez[n]) > NKEY else []
        while b and b[-1] is None:
            b.pop()
        ezb.append(b)
        ez[n] = ez[n][:NKEY]
        while ez[n] and ez[n][-1] is None:
            ez[n].pop()
        if b and n not in blockF:
            say('STOP: record %d uses block components without a block chart' % n)
            sys.exit(3)
    say('v9 blocks: %d records with block discs used' % sum(1 for b in ezb if b))
    for nm, g, rs in chunks:
        if nm[0] in ('p', 'k'):
            continue
        if nm[0] == 'w':

            L = ['import UREC.PairKeyV1', 'import %s.R%s' % (NS, nm)] + HDR + [
                '/-! # %s.E%s (dapT1b1; py/gen_urec_region_v5.py): chart-W2 raw-key discs of the records of %s.R%s (hullB of the '
                'F tube, encW2 over ivOf CSc HSc, UREC.PairKey.hencW2) -/' % (NS, nm, NS, nm), '', 'namespace %s.E%s' % (NS, nm), '',
                'open PTM PTMCore1 NECK1.CellGlue3 NECK1.CellGlue4 %s.R%s' % (NS, nm), '']
            for n in rs:
                l, loc = recs[n]['leaf'], recs[n]['loc']
                t, Fb, Ub, dU = rd_of(l)
                L.append('noncomputable abbrev hF_%d : List (ℤ × ℤ × ℕ) := [%s]' % (loc, ', '.join('(%d, %d, %d)' % x for x in Fb[:4])))
                L.append('theorem hFb_%d : UREC.PairKey.hullB %s tF_%d hF_%d = true := by decide +kernel' % (loc, LAY, loc, loc))
                L.append('noncomputable def ez_%d : List (Option DZ) := [%s]' % (loc, ', '.join(G5.zlit(Z) for Z in ez[n])))
                L.append('theorem hi_%d : inclAll (UREC.PairKey.encW2 (ivOf CSc HSc) (UREC.PairKey.fD %s.SC hF_%d 0) '
                         '(UREC.PairKey.fD %s.SC hF_%d 1) (UREC.PairKey.fD %s.SC hF_%d 2) (UREC.PairKey.fD %s.SC hF_%d 3)) ez_%d = true := '
                         'by decide +kernel' % (loc, LAY, loc, LAY, loc, LAY, loc, LAY, loc, loc))
                L.append('theorem z_%d : %s rec_%d ez_%d := fun P hP u2 u3 X hz m =>' % (loc, 'SM1K.W2Z.EncZ' if is_w2r(l) else 'RecEncZ', loc, loc))
                L.append('  UREC.PairKey.hencW2 hL %s.box_ok hF_%d (by decide) (by show hF_%d.length ≤ KF_%d.m; rw [hmF_%d]; decide) '
                         'hFb_%d (ivOf CSc HSc) ez_%d (by decide) hi_%d (inR := inBase) (inLeaf := fun _ => True) '
                         '(fun P hP _ => ivMem_of_cellBase (by decide) hP) (memL := rec_%d.memT) (fun _ _ h => h) P hP trivial u2 u3 X hz m'
                         % (l['mod'], loc, loc, loc, loc, loc, loc, loc, loc))
            L += ['', 'end %s.E%s' % (NS, nm), ''] + ['#print axioms %s.E%s.z_%d' % (NS, nm, recs[n]['loc']) for n in rs]
            with open(os.path.join(outd, 'E%s.lean' % nm), 'w') as f:
                f.write('\n'.join(L) + '\n')
            continue
        emods = sorted(set(recs[n]['leaf']['mod'] for n in rs))
        L = ['import NECK1.CellGlueV4', 'import %s.R%s' % (NS, nm)] + ['import %s' % bmod[m] for m in emods] + HDR + [
            '/-! # %s.E%s (dapT1b1; py/gen_urec_region_v1.py): CellGlueV4 key discs of the records of %s.R%s over their base -/'
            % (NS, nm, NS, nm), '', 'namespace %s.E%s' % (NS, nm), '',
            'open PTM PTMCore1 NECK1.CellGlue3 NECK1.CellGlue4 %s.R%s' % (NS, nm), '',
            'noncomputable def iv : CIv := ivOf CSc HSc', 'theorem hivb : ivB iv = true := by decide +kernel',
            'theorem hiv : ∀ P, inBase P → IvMem iv P := fun P hP => ivMem_of_cellBase (by decide) hP', '']
        for n in rs:
            l, loc = recs[n]['leaf'], recs[n]['loc']
            mod, iF = l['mod'], l['iF']
            ch = l['chart']
            rd = '%s.rd_%d' % (bmod[mod], iF)
            bb = '%s.b_%d' % (bmod[mod], iF)
            if ch == 'HR':
                raw = 'rawEnc4_old rec_%d iv %s (by decide) (rawEnc_HR hL rec_%d rfl %s.box_ok hD_%d iv %s rfl %s)' % (
                    loc, rd, loc, mod, loc, rd, bb)
            else:
                raw = 'rawEnc4_old rec_%d iv %s (by decide) (%s hL rec_%d rfl %s.box_ok hD_%d iv hivb hiv %s rfl %s)' % (
                    loc, rd, G3.THM[ch], loc, mod, loc, rd, bb)
            L.append('theorem e_%d : RecEnc4 rec_%d (kapEnc4 %s.SC iv %s) :=' % (loc, loc, LAY, rd))
            L.append('  recEnc4_of hL rec_%d %s.box_ok hD_%d iv %s rfl %s (%s)' % (loc, mod, loc, rd, bb, raw))
            L.append('noncomputable def ez_%d : List (Option DZ) := [%s]' % (loc, ', '.join(G5.zlit(Z) for Z in ez[n])))
            L.append('theorem z_%d : RecEncZ rec_%d ez_%d := recEncZ_of e_%d (by decide +kernel)' % (loc, loc, loc, loc))
        L += ['', 'end %s.E%s' % (NS, nm), ''] + ['#print axioms %s.E%s.z_%d' % (NS, nm, recs[n]['loc']) for n in rs]
        with open(os.path.join(outd, 'E%s.lean' % nm), 'w') as f:
            f.write('\n'.join(L) + '\n')

    useto = sorted(set((r['leaf']['mod'], r['leaf']['jU']) for r in recs))
    has_crn = any(r['leaf']['chart'] in CRN_CHARTS for r in recs)
    has_pin = any(r['leaf']['pp'] > 1 for r in recs)
    SAMEU = len(useto) == 1 and not NOSAMEU and not has_pin and not has_crn
    R = [0, 0]
    if SAMEU:
        lmod, ljU = useto[0]
        lfns = recs[0]['leaf']['fns']
        lbox = recs[0]['leaf']['box']
        assert contains(lbox, region)
        km = kmod_of(lmod)
        say('SAMEU: every record uses %s U record %d: memU = its U tube over the leaf box' % (lmod, ljU))
        L = ['import NECK1.CellUGlueV2', 'import UREC.TinSubV3', 'import NECK1.LayP1d9', 'import %s' % lmod, 'import %sFacts' % lmod,
             'import %s' % km] + HDR + [
            '/-! # %s.UReg (dapT1b1; py/gen_urec_region_v2.py): region data with memU = the U tube of the region\'s one leaf '
            'module %s (record %d) over its leaf box; hUuniq_cell2 -/' % (NS, lmod, ljU), '',
            'namespace %s.UReg' % NS, '', 'open PTM PTMCore1 CHTail.LC CHTail.GK %s NECK1.UUniqLN' % km, '',
            'theorem hLR : LayOK %s := ⟨%s_ok, by decide, by decide⟩' % (LAY, LAY),
            'noncomputable abbrev CSR : List ℤ := [%s]' % ', '.join(ilit(x) for x in region[0]),
            'noncomputable abbrev HSR : List ℕ := [%s]' % ', '.join(nlit(x) for x in region[1]),
            'noncomputable abbrev tUc : Tube := decTubeS %s (%s.TS.getD %d default)' % (LAY, lmod, ljU),
            'noncomputable abbrev KUc : Kind := KT.getD (%s.TS.getD %d default).kind default' % (lmod, ljU),
            'theorem hFc : TubeFactsC %s %s.CS %s.HS KUc tUc :=' % (LAY, lmod, lmod),
            '  %s.root_facts hLR (i := %d) (by decide) (by decide) (by decide)' % (lfns, ljU),
            'theorem hmc : tUc.cen.length = 2 := by decide +kernel',
            'theorem hcontR : NECK1H.Cell.boxInB CSR HSR %s.CS %s.HS = true := by decide' % (lmod, lmod),
            'theorem hokb2 : NECK1.CellU2.boxOKB2 CSR HSR = true := by decide +kernel',
            'theorem hokb : NECK1.CellU.boxOKB CSR HSR = true := by decide +kernel',
            'theorem hIn2 : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox %s.SC %s.CS %s.HS P ∧ NECK1.CellU2.BoxOK2 P :=' % (
                LAY, lmod, lmod),
            '  fun P hP => ⟨NECK1H.Cell.inBox_mono hcontR hP.1, (NECK1.CellU2.inBox_boxOK2_of_cellBase hokb2 hP).2⟩', '',
            '/-- the region U tube = the leaf U tube -/',
            'noncomputable def memU : (ℕ → ℝ) → ℂ × ℂ → Prop := memUL %s %s.CS %s.HS tUc' % (LAY, lmod, lmod), '',
            'theorem hUuniq : ∀ (P : ℕ → ℝ) (delta sgm : ℝ) (p : LPt), NECK1H.Cell.cellBase CSR HSR P → LeadChartSU delta 0 sgm p →',
            '    CHTail.LN.Rel_LN P p.base → memU P (p.u2, p.u3) → ∀ rt : ℂ × ℂ, IsURootP p rt → memU P rt → rt = (p.u2, p.u3) :=',
            '  NECK1.CellU2.hUuniq_cell2 (ly := %s) rfl (by decide +kernel) rfl rfl rfl hmc hFc hIn2' % LAY, '',
            'end %s.UReg' % NS, '', '#print axioms %s.UReg.hUuniq' % NS]
        OKB1 = boxokb1(list(region[0]), list(region[1]))
        if not OKB1:
            say('hokb NOT emitted: NECK1.CellU.boxOKB is false on the region box (v1 needs 8 (cs1 + hs1) <= 2^96, ...); UReg keeps hokb2 / hIn2 (v2 facts)')
        L = [x for x in L if OKB1 or not x.startswith('theorem hokb : ')]
        with open(os.path.join(outd, 'UReg.lean'), 'w') as f:
            f.write('\n'.join(L) + '\n')
        for nm, g, rs in chunks:
            L = ['import UREC.TinSubV3', 'import %s.UReg' % NS, 'import %s.R%s' % (NS, nm)] + HDR + [
                '/-! # %s.T%s (dapT1b1; py/gen_urec_region_v2.py): hTin of the records of %s.R%s into the region U tube = their own '
                'leaf U tube (UREC.TinS.hTinSame) -/' % (NS, nm, NS, nm), '', 'namespace %s.T%s' % (NS, nm), '',
                'open PTM PTMCore1 CHTail.LC CHTail.GK %s.UReg %s.R%s' % (NS, NS, nm), '']
            for n in rs:
                loc = recs[n]['loc']
                L.append('theorem tin_%d : ∀ P, NECK1H.Cell.cellBase CSc HSc P → ∀ z, rec_%d.memT P z → memU P (CHTail.LN.ucInv_LN P '
                         '(z 0, z 1)) :=' % (loc, loc))
                L.append('  UREC.TinS.hTinSame rec_%d (fun P hP => ⟨hP.2.1, hP.2.2⟩) hD_%d' % (loc, loc))
            L += ['', 'end %s.T%s' % (NS, nm), ''] + ['#print axioms %s.T%s.tin_%d' % (NS, nm, recs[n]['loc']) for n in rs]
            with open(os.path.join(outd, 'T%s.lean' % nm), 'w') as f:
                f.write('\n'.join(L) + '\n')
    else:

        LN.set_sc(SC)
        FU, OU = LN.prog_U()
        KU = RB.make_kind(ly, 2, FU, OU)
        umods = {}
        mpp = {}
        for r in recs:
            umods.setdefault(r['leaf']['mod'], rd_of(r['leaf'])[3])
            mpp[r['leaf']['mod']] = r['leaf']['pp']
        mbox = {r['leaf']['mod']: r['leaf']['gbox'] for r in recs}
        refs = [m for m in umods if mpp[m] == 1 and contains(mbox[m], region)]
        if not refs:
            say('STOP: no leaf box contains the region (no region U record)')
            sys.exit(3)

        def ref_rec(m_):
            hp_ = CU.halving_path(mbox[m_][0], mbox[m_][1], region[0], region[1])
            rc_ = dict(umods[m_], atoms=[], keys=[])
            if hp_ is None:
                return sub_rec_aff(LN, ly, rc_, mbox[m_][0], mbox[m_][1], region[0], region[1])
            for dim_, sg_ in hp_:
                rc_ = SP.sub_rec(ly, rc_, dim_, sg_)
            return rc_

        def ref_ok(m_):
            rc_, r_ = ref_rec(m_), 1 << 88
            d_ = RB5.dec_tubeS(ly, RB5.enc_tubeS(ly, dict(kind=0, cen=rc_['cen'], rad=[r_, r_], Y=rc_['Y'], seed=rc_['seed'], atoms=[], keys=[])))
            return RB2.tubeBT(ly, KU, RB.pins(ly, region[0], region[1]), d_)
        ref = None
        for m_ in sorted(refs, key=lambda m: sum(mbox[m][1])):
            if ref_ok(m_):
                ref = m_
                break
            say('sm11: U record of %s fails the region tube check at radius 2^-8, next leaf' % m_)
        if ref is None:
            say('STOP: no leaf U record passes the region tube check')
            sys.exit(3)
        hp = CU.halving_path(mbox[ref][0], mbox[ref][1], region[0], region[1])
        rc = dict(umods[ref], atoms=[], keys=[])
        if hp is not None:
            for dim, sg in hp:
                rc = SP.sub_rec(ly, rc, dim, sg)
            say('region U record: %s re-expanded by %d halvings' % (ref, len(hp)))
        else:
            rc = sub_rec_aff(LN, ly, rc, mbox[ref][0], mbox[ref][1], region[0], region[1])
            say('region U record: %s re-expanded by the general AFFINE map (region not a dyadic sub-box)' % ref)
            hp = []
        regc_cache = {}

        def regc(box, k):
            key = (tuple(box[0]), tuple(box[1]), k)
            if key not in regc_cache:
                regc_cache[key] = CU.compose_disc(ly, rc['cen'][k], region[0], region[1], box[0], box[1])
            return regc_cache[key]
        sub_cache = {}

        def subd(mod, box, k):
            key = (mod, tuple(box[0]), tuple(box[1]), k)
            if key not in sub_cache:
                b_in = (g_box_for_e_box(box, mpp[mod], mbox[mod]) if mpp[mod] > 1 else
                        ((nt_gbox_cut(box, mbox[mod]) if NTUNION else nt_gbox(box, mbox[mod])) if mpp[mod] == -1 else
                         ((tr_gbox_cut(box, mbox[mod]) if NTUNION else tr_gbox(box, mbox[mod])) if mpp[mod] == -2 else
                          (c5l_gbox_cut(box, mbox[mod]) if mpp[mod] == -3 else box))))
                sub_cache[key] = CU.compose_disc(ly, umods[mod]['cen'][k], mbox[mod][0], mbox[mod][1], b_in[0], b_in[1])
            return sub_cache[key]

        def term(mod, box, k):
            c, rho = subd(mod, box, k)
            C, rhoc = regc(box, k)
            return umods[mod]['rad'][k] + rho + CU.cdist(c, C) + rhoc

        def slice_tree(box, gmods, target, depth):
            worst = max(term(m, box, k) for m in gmods for k in range(2))
            if worst <= target or depth >= 6:
                return ('lf', box)
            best = None
            for a in range(3):
                if box[1][a] % 2:
                    continue
                lo, hi = half(box, a)
                w = max(term(m, b, k) for b in (lo, hi) for m in gmods for k in range(2))
                if best is None or w < best[0]:
                    best = (w, a, lo, hi)
            if best is None:
                return ('lf', box)
            return ('sp', best[1], box, slice_tree(best[2], gmods, target, depth + 1), slice_tree(best[3], gmods, target, depth + 1))
        target = max(term(r['leaf']['mod'], r['base'], k) for r in recs for k in range(2))
        ok = False
        for attempt in range(6):
            stree = {}
            for g in range(len(bases)):
                gm = sorted(set(r['leaf']['mod'] for r in recs if r['g'] == g))
                stree[g] = slice_tree(bases[g], gm, target, 0)

            def leaves_of(t):
                return [t[1]] if t[0] == 'lf' else leaves_of(t[3]) + leaves_of(t[4])
            R = [0, 0]
            for g in range(len(bases)):
                gm = sorted(set(r['leaf']['mod'] for r in recs if r['g'] == g))
                for b in leaves_of(stree[g]):
                    for m in gm:
                        for k in range(2):
                            R[k] = max(R[k], term(m, b, k))
            R = [x + (x >> 12) + 64 for x in R]
            urec = dict(kind=0, cen=rc['cen'], rad=R, Y=rc['Y'], seed=rc['seed'], atoms=[], keys=[])
            eU = RB5.enc_tubeS(ly, urec)
            dUc = RB5.dec_tubeS(ly, eU)
            ok = RB2.tubeBT(ly, KU, RB.pins(ly, region[0], region[1]), dUc)
            nsl = sum(len(leaves_of(stree[g])) for g in range(len(bases)))
            say('U attempt %d: target %d, slices %d, R %d %d (R/2^96 %.5f %.5f), tube check %s' % (
                attempt, target, nsl, R[0], R[1], R[0] / 2 ** 96, R[1] / 2 ** 96, ok))
            if ok:
                break
            target //= 2
        if not ok:
            say('STOP: no slice target passes the region tube check')
            sys.exit(3)
        if DRY:
            say('DRY OK: %d records, %d classes, %d cross-class pairs, 0 certificate failures, %d records with block discs, U slices %d'
                % (nrec, K, npair, sum(1 for b in ezb if b), nsl))
            summ.close()
            return

        if PACKPK and pkw:
            pk_pack_emit(sroot, RT, pkw, LAY)
        for wmod_, (pl_, ph_, pcs_, phs_) in (sorted(pkw.items()) if not PACKPK else []):
            wpath = os.path.join(sroot, *wmod_.split('.')) + '.lean'
            os.makedirs(os.path.dirname(wpath), exist_ok=True)
            with open(wpath, 'w') as f_:
                f_.write('\n'.join(['import %s' % pl_, 'import PTMCore1.LayV1', 'import NTCHART1.KindsNEV1'] + HDR + [
                    '/-! # %s (dapT1b1b; generator v11m): the box of the PK2 module %s -/' % (wmod_, pl_), '',
                    'namespace %s' % wmod_, '', 'open PTM PTMCore1', '',
                    'noncomputable abbrev CS : List Int := %s' % pcs_, 'noncomputable abbrev HS : List Nat := %s' % phs_, '',
                    'theorem box_ok : boxB %s CS HS = true := by decide +kernel' % LAY, '', 'end %s' % wmod_, '',
                    '#print axioms %s.box_ok' % wmod_]) + '\n')
            with open(wpath[:-5] + 'Facts.lean', 'w') as f_:
                f_.write('\n'.join(['import %s' % wmod_, 'import %s' % ph_] + HDR + [
                    '/-! # %sFacts (dapT1b1b; generator v11m): the record theorems of the PK2 module %s -/' % (wmod_, ph_)]) + '\n')
        if pkw:
            say('v11m: %d PK2 wrapper modules (%d PK records)' % (len(pkw), sum(pkn.values())))
        E5.emit_leafd(os.path.join(outd, 'U.lean'), '%s.U' % NS, LAY, KMOD, KMOD, list(region[0]), list(region[1]), [eU], 1,
                      '%s.U' % NS, par=[None], doc='%s region U record (re-expanded from %s, slice radius).' % (RT, ref), fmt=5)
        E5.emit_factsd(os.path.join(outd, 'UFacts.lean'), '%s.UF' % NS, LAY, '%s.U' % NS, '%s.U' % NS, KMOD, dep=False, fmt=5)

        L = ['import NECK1.CellUGlueV2', 'import SPSP4.D3PTMSubDiscKV1', 'import UREC.TinSubV2', 'import NECK1.LayP1d9',
             'import %s.U' % NS, 'import %s.UFacts' % NS] + HDR + [
            '/-! # %s.UReg (dapT1b1; py/gen_urec_region_v1.py): region U tube (memU, hUuniq_cell2), per-base slice trees '
            '(Bool-checked halvings), region-centre mk / subDisc facts per slice -/' % NS, '',
            'namespace %s.UReg' % NS, '', 'open PTM PTMCore1 CHTail.LC CHTail.GK %s NECK1.UUniqLN' % KMOD, '',
            'theorem hLR : LayOK %s := ⟨%s_ok, by decide, by decide⟩' % (LAY, LAY),
            'noncomputable abbrev CSR : List ℤ := [%s]' % ', '.join(ilit(x) for x in region[0]),
            'noncomputable abbrev HSR : List ℕ := [%s]' % ', '.join(nlit(x) for x in region[1]),
            'noncomputable abbrev tUc : Tube := decTubeS %s (%s.U.TS.getD 0 default)' % (LAY, NS),
            'noncomputable abbrev KUc : Kind := KT.getD (%s.U.TS.getD 0 default).kind default' % NS,
            'theorem hFc : TubeFactsC %s CSR HSR KUc tUc :=' % LAY,
            '  %s.UF.facts hLR (i := 0) (by decide) (by decide)' % NS,
            'theorem hmc : tUc.cen.length = 2 := by decide +kernel',
            'theorem hokb2 : NECK1.CellU2.boxOKB2 CSR HSR = true := by decide +kernel',
            'theorem hokb : NECK1.CellU.boxOKB CSR HSR = true := by decide +kernel',
            'theorem hIn2 : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox %s.SC CSR HSR P ∧ NECK1.CellU2.BoxOK2 P :=' % LAY,
            '  fun P hP => NECK1.CellU2.inBox_boxOK2_of_cellBase hokb2 hP', '',
            'noncomputable def memU : (ℕ → ℝ) → ℂ × ℂ → Prop := memUL %s CSR HSR tUc' % LAY, '',
            'theorem hUuniq : ∀ (P : ℕ → ℝ) (delta sgm : ℝ) (p : LPt), NECK1H.Cell.cellBase CSR HSR P → LeadChartSU delta 0 sgm p →',
            '    CHTail.LN.Rel_LN P p.base → memU P (p.u2, p.u3) → ∀ rt : ℂ × ℂ, IsURootP p rt → memU P rt → rt = (p.u2, p.u3) :=',
            '  NECK1.CellU2.hUuniq_cell2 (ly := %s) rfl (by decide) rfl rfl rfl hmc hFc hIn2' % LAY, '']
        for k in range(2):
            L.append('theorem mkc_%d : (mk %s (tUc.cen.getD %d (0, 0)).1 (tUc.cen.getD %d (0, 0)).2).2 = true := by decide +kernel'
                     % (k, LAY, k, k))
        sl_id = {}
        sp_facts = {}

        def boxname(box):
            key = (tuple(box[0]), tuple(box[1]))
            if key not in sl_id:
                sl_id[key] = len(sl_id)
                j = sl_id[key]
                L.append('noncomputable abbrev CSB%d : List ℤ := [%s]' % (j, ', '.join(ilit(x) for x in box[0])))
                L.append('noncomputable abbrev HSB%d : List ℕ := [%s]' % (j, ', '.join(nlit(x) for x in box[1])))
            return sl_id[key]

        def walk(t):
            if t[0] == 'lf':
                j = boxname(t[1])
                if ('box', j) not in sp_facts:
                    sp_facts[('box', j)] = True
                    L.append('theorem hbox_B%d : boxB %s CSB%d HSB%d = true := by decide +kernel' % (j, LAY, j, j))
                    for k in range(2):
                        (C, rhoc) = regc(t[1], k)
                        L.append('theorem sdkc_B%d_%d : SPSP1.D3PTM.subDiscK %s (tUc.cen.getD %d (0, 0)) CSR HSR CSB%d HSB%d (%d, %d) %d '
                                 '= true := by decide +kernel' % (j, k, LAY, k, j, j, C[0], C[1], rhoc))
                        L.append('theorem sdc_B%d_%d : SPSP1.D3PTM.subDiscB %s (tUc.cen.getD %d (0, 0)) CSR HSR CSB%d HSB%d (%d, %d) %d '
                                 '= true := SPSP1.D3PTM.subDiscK_imp sdkc_B%d_%d' % (j, k, LAY, k, j, j, C[0], C[1], rhoc, j, k))
                return
            a, box, lo, hi = t[1], t[2], t[3], t[4]
            jb = boxname(box)
            jl, jh = boxname(lo[1] if lo[0] == 'lf' else lo[2]), boxname(hi[1] if hi[0] == 'lf' else hi[2])
            if ('sp', jb, a) not in sp_facts:
                sp_facts[('sp', jb, a)] = (a, jl, jh)
                L.append('theorem hsplit_B%d_a%d : UREC.TinS.halfB %d CSB%d HSB%d CSB%d HSB%d CSB%d HSB%d = true := by decide +kernel'
                         % (jb, a, a, jb, jb, jl, jl, jh, jh))
            walk(lo)
            walk(hi)
        for g in range(len(bases)):
            boxname(bases[g])
            walk(stree[g])
        L += ['', 'end %s.UReg' % NS, '', '#print axioms %s.UReg.hUuniq' % NS]
        OKB1 = boxokb1(list(region[0]), list(region[1]))
        if not OKB1:
            say('hokb NOT emitted: NECK1.CellU.boxOKB is false on the region box (v1 needs 8 (cs1 + hs1) <= 2^96, ...); UReg keeps hokb2 / hIn2 (v2 facts)')
        L = [x for x in L if OKB1 or not x.startswith('theorem hokb : ')]
        with open(os.path.join(outd, 'UReg.lean'), 'w') as f:
            f.write('\n'.join(L) + '\n')

        for nm, g, rs in chunks:
            if nm[0] in ('p', 'k'):
                continue
            emods = sorted(set(recs[n]['leaf']['mod'] for n in rs))
            L = ['import %s.UReg' % NS, 'import %s.R%s' % (NS, nm)] + ['import %s' % bmod[m] for m in emods] + HDR + [
                '/-! # %s.T%s (dapT1b1; py/gen_urec_region_v1.py): hTin of the records of %s.R%s into the region U tube '
                '(UREC.TinS.hTinAt on each slice of the base) -/' % (NS, nm, NS, nm), '', 'namespace %s.T%s' % (NS, nm), '',
                'open PTM PTMCore1 CHTail.LC CHTail.GK %s NECK1.UUniqLN %s.UReg %s.R%s' % (KMOD, NS, NS, nm), '']
            aid = {}
            lfs = []

            def collect(t):
                if t[0] == 'lf':
                    lfs.append(t[1])
                else:
                    collect(t[3])
                    collect(t[4])
            collect(stree[g])
            for a, mod in enumerate(emods):
                aid[mod] = a
                jU = next(recs[n]['leaf']['jU'] for n in rs if recs[n]['leaf']['mod'] == mod)
                L.append('noncomputable abbrev tUl_%d : Tube := decTubeS %s (%s.TS.getD %d default)' % (a, LAY, mod, jU))
                for k in range(2):
                    L.append('theorem mk_%d_%d : (mk %s (tUl_%d.cen.getD %d (0, 0)).1 (tUl_%d.cen.getD %d (0, 0)).2).2 = true := %s.mku_%d'
                             % (a, k, LAY, a, k, a, k, bmod[mod], k))
                for b in lfs:
                    j = sl_id[(tuple(b[0]), tuple(b[1]))]
                    for k in range(2):
                        c, rho = subd(mod, b, k)
                        L.append('theorem sdk_%d_%d_%d : SPSP1.D3PTM.subDiscK %s (tUl_%d.cen.getD %d (0, 0)) %s.CS %s.HS CSB%d HSB%d '
                                 '(%d, %d) %d = true := by decide +kernel' % (a, j, k, LAY, a, k, mod, mod, j, j, c[0], c[1], rho))
                        L.append('theorem sd_%d_%d_%d : SPSP1.D3PTM.subDiscB %s (tUl_%d.cen.getD %d (0, 0)) %s.CS %s.HS CSB%d HSB%d '
                                 '(%d, %d) %d = true := SPSP1.D3PTM.subDiscK_imp sdk_%d_%d_%d' % (
                                     a, j, k, LAY, a, k, mod, mod, j, j, c[0], c[1], rho, a, j, k))
            L.append('')

            def at(n, b, hname):
                loc, mod = recs[n]['loc'], recs[n]['leaf']['mod']
                a = aid[mod]
                j = sl_id[(tuple(b[0]), tuple(b[1]))]
                (c0, r0), (c1, r1) = subd(mod, b, 0), subd(mod, b, 1)
                (C0, rc0), (C1, rc1) = regc(b, 0), regc(b, 1)
                return (('SM1K.W2Z.hTinAt' if is_w2r(recs[n]['leaf']) else 'UREC.TinS.hTinAt') + ' hL rfl rec_%d hD_%d hG2_%d hbox_B%d hmc (%d, %d) (%d, %d) (%d, %d) (%d, %d) %d %d %d %d '
                        'mk_%d_0 mk_%d_1 sd_%d_%d_0 sd_%d_%d_1 mkc_0 mkc_1 sdc_B%d_0 sdc_B%d_1 (by decide +kernel) (by decide +kernel) '
                        'P %s hP.2.1 hP.2.2' % (loc, loc, loc, j, c0[0], c0[1], c1[0], c1[1], C0[0], C0[1], C1[0], C1[1], r0, r1,
                                                rc0, rc1, a, a, a, j, a, j, j, j, hname))

            def proof(n, t, hname, ind):
                if t[0] == 'lf':
                    return ['%sexact %s' % (ind, at(n, t[1], hname))]
                jb = sl_id[(tuple(t[2][0]), tuple(t[2][1]))]
                h2 = 'h%d' % len(ind)
                out = ['%srcases UREC.TinS.inBox_split2 %d hsplit_B%d_a%d %s with %s | %s' % (ind, t[1], jb, t[1], hname, h2, h2)]
                out.append('%s· ' % ind + proof(n, t[3], h2, ind + '  ')[0].lstrip())
                out += proof(n, t[3], h2, ind + '  ')[1:]
                sub = proof(n, t[4], h2, ind + '  ')
                out.append('%s· ' % ind + sub[0].lstrip())
                out += sub[1:]
                return out
            for n in rs:
                loc = recs[n]['loc']
                L.append('theorem tin_%d : ∀ P, NECK1H.Cell.cellBase CSc HSc P → ∀ z, rec_%d.memT P z → memU P (CHTail.LN.ucInv_LN P '
                         '(z 0, z 1)) := by' % (loc, loc))
                L.append('  intro P hP')
                L += proof(n, stree[g], 'hP.1', '  ')
            L += ['', 'end %s.T%s' % (NS, nm), ''] + ['#print axioms %s.T%s.tin_%d' % (NS, nm, recs[n]['loc']) for n in rs]
            with open(os.path.join(outd, 'T%s.lean' % nm), 'w') as f:
                f.write('\n'.join(L) + '\n')

        for nm, g, rs in chunks:
            if nm[0] != 'p':
                continue
            certs = sorted(set(recs[n]['leaf']['cert'] for n in rs))
            L = ['import UREC.PairLeafW1', 'import %s.UReg' % NS] + ['import %sV1' % c for c in certs] + HDR + [
                '/-! # %s.P%s (dapT1b1; py/gen_urec_region_v5.py): bigR1h1 W2 pair records on base %d as weighted leaves (count 2): '
                'keys (UREC.PairKey.hencW2 on the hull), hTin (UREC.PairKey.hTinAtU on the slices), hcert_pair instance, '
                'UREC.LeafW.ofPairW2 -/' % (NS, nm, g), '', 'namespace %s.P%s' % (NS, nm), '',
                'open PTM PTMCore1 CHTail.LC CHTail.GK D3Mult.D3Inst NECK1.CellGlue3 NECK1.CellGlue4 %s.UReg' % NS, '',
                'theorem hL : LayOK %s := ⟨%s_ok, by decide, by decide⟩' % (LAY, LAY),
                'noncomputable abbrev CSc : List ℤ := [%s]' % ', '.join('(%d : ℤ)' % v for v in bases[g][0]),
                'noncomputable abbrev HSc : List ℕ := [%s]' % ', '.join('(%d : ℕ)' % v for v in bases[g][1]), '']
            lfs = []

            def collectP(t):
                if t[0] == 'lf':
                    lfs.append(t[1])
                else:
                    collectP(t[3])
                    collectP(t[4])
            collectP(stree[g])
            for n in rs:
                l, loc = recs[n]['leaf'], recs[n]['loc']
                rns, hns, gns, cns = l['mod'], l['hull'], l['glue'], l['cert']
                t, Fb, Ub, dU = rd_of(l)
                L.append('theorem contP_%d : NECK1H.Cell.boxInB CSc HSc %s.CS %s.HS = true := by decide' % (loc, rns, rns))
                L.append('noncomputable abbrev hF_%d : List (ℤ × ℤ × ℕ) := [%s]' % (loc, ', '.join('(%d, %d, %d)' % x for x in Fb[:4])))
                L.append('theorem hFb_%d : UREC.PairKey.hullB %s (decTube %s %s.RH) hF_%d = true := by decide +kernel' % (
                    loc, LAY, LAY, hns, loc))
                L.append('theorem hm_%d : hF_%d.length ≤ %s.K_H.m := by decide +kernel' % (loc, loc, hns))
                L.append('noncomputable def ez_%d : List (Option DZ) := [%s]' % (loc, ', '.join(G5.zlit(Z) for Z in ez[n])))
                L.append('theorem hi_%d : inclAll (UREC.PairKey.encW2 (ivOf CSc HSc) (UREC.PairKey.fD %s.SC hF_%d 0) '
                         '(UREC.PairKey.fD %s.SC hF_%d 1) (UREC.PairKey.fD %s.SC hF_%d 2) (UREC.PairKey.fD %s.SC hF_%d 3)) ez_%d = true := '
                         'by decide +kernel' % (loc, LAY, loc, LAY, loc, LAY, loc, LAY, loc, loc))
                L.append('theorem henc_%d : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox %s.SC CSc HSc P → ∀ (u2 u3 : ℂ) '
                         '(X : D3Mult.D3Inst.D3Sol), %s.memTP P (CHTail.LN.lnW2Kind.zOf P u2 u3 X) → ∀ m, encMemZ (ez_%d.getD m none) '
                         '(kapC4 m P u2 u3 X) :=' % (loc, LAY, gns, loc))
                L.append('  UREC.PairKey.hencW2 %s.lay_ok %s.box_ok hF_%d (by decide) hm_%d hFb_%d (ivOf CSc HSc) ez_%d (by decide) hi_%d'
                         % (rns, rns, loc, loc, loc, loc, loc))
                L.append('    (inR := NECK1H.Cell.cellBase CSR HSR) (inLeaf := fun P => InBox %s.SC CSc HSc P)' % LAY)
                L.append('    (fun P hR hLf => ivMem_of_cellBase (by decide) ⟨hLf, hR.2.1, hR.2.2⟩) %s.memTP_sub_hull' % gns)

                L.append('noncomputable abbrev tUp_%d : Tube := decTube %s %s.RU' % (loc, LAY, rns))
                for k in range(2):
                    L.append('theorem mkp_%d_%d : (mk %s (tUp_%d.cen.getD %d (0, 0)).1 (tUp_%d.cen.getD %d (0, 0)).2).2 = true := '
                             'by decide +kernel' % (loc, k, LAY, loc, k, loc, k))
                for b in lfs:
                    j = sl_id[(tuple(b[0]), tuple(b[1]))]
                    for k in range(2):
                        c, rho = subd(rns, b, k)
                        L.append('theorem sdkp_%d_%d_%d : SPSP1.D3PTM.subDiscK %s (tUp_%d.cen.getD %d (0, 0)) %s.CS %s.HS CSB%d HSB%d '
                                 '(%d, %d) %d = true := by decide +kernel' % (loc, j, k, LAY, loc, k, rns, rns, j, j, c[0], c[1], rho))
                        L.append('theorem sdp_%d_%d_%d : SPSP1.D3PTM.subDiscB %s (tUp_%d.cen.getD %d (0, 0)) %s.CS %s.HS CSB%d HSB%d '
                                 '(%d, %d) %d = true := SPSP1.D3PTM.subDiscK_imp sdkp_%d_%d_%d' % (
                                     loc, j, k, LAY, loc, k, rns, rns, j, j, c[0], c[1], rho, loc, j, k))

                def atP(b, hname, loc=loc, rns=rns):
                    j = sl_id[(tuple(b[0]), tuple(b[1]))]
                    (c0, r0), (c1, r1) = subd(rns, b, 0), subd(rns, b, 1)
                    (C0, rc0), (C1, rc1) = regc(b, 0), regc(b, 1)
                    return ('UREC.PairKey.hTinAtU hL rfl %s.lifted_facts %s.ru_len hbox_B%d hmc (%d, %d) (%d, %d) (%d, %d) (%d, %d) %d %d %d %d '
                            'mkp_%d_0 mkp_%d_1 sdp_%d_%d_0 sdp_%d_%d_1 mkc_0 mkc_1 sdc_B%d_0 sdc_B%d_1 (by decide +kernel) (by decide +kernel) '
                            'P %s hP.1.2.1 hP.1.2.2 z hz.1 hz.2.2.1' % (rns, rns, j, c0[0], c0[1], c1[0], c1[1], C0[0], C0[1], C1[0],
                                                                    C1[1], r0, r1, rc0, rc1, loc, loc, loc, j, loc, j, j, j, hname))

                def proofP(t, hname, ind):
                    if t[0] == 'lf':
                        return ['%sexact %s' % (ind, atP(t[1], hname))]
                    jb = sl_id[(tuple(t[2][0]), tuple(t[2][1]))]
                    h2 = 'h%d' % len(ind)
                    out = ['%srcases UREC.TinS.inBox_split2 %d hsplit_B%d_a%d %s with %s | %s' % (ind, t[1], jb, t[1], hname, h2, h2)]
                    s1 = proofP(t[3], h2, ind + '  ')
                    out.append('%s· ' % ind + s1[0].lstrip())
                    out += s1[1:]
                    s2 = proofP(t[4], h2, ind + '  ')
                    out.append('%s· ' % ind + s2[0].lstrip())
                    out += s2[1:]
                    return out
                L.append('theorem tin_%d : ∀ P, (NECK1H.Cell.cellBase CSR HSR P ∧ InBox %s.SC CSc HSc P) → ∀ z, %s.memTP P z → '
                         'memU P (CHTail.LN.ucInv_LN P (z 0, z 1)) := by' % (loc, LAY, gns))
                L.append('  intro P hP z hz')
                L += proofP(stree[g], 'hP.2', '  ')

                L.append('theorem hcertP_%d : ∀ (delta : ℝ) (P : ℕ → ℝ) (p : LPt), NECK1H.Cell.cellBase CSR HSR P → InBox %s.SC CSc HSc P → '
                         'LeadChartSU delta 0 1 p → CHTail.LN.Rel_LN P p.base → memU P (p.u2, p.u3) → ∃ T : Finset D3Mult.D3Inst.D3Sol, '
                         '(∀ s ∈ T, %s.memTP P (CHTail.LN.lnW2Kind.zOf P p.u2 p.u3 s) ∧ GenAt p.base s) ∧ (∀ s ∈ T, negC s ∉ T) ∧ '
                         '2 ≤ ∑ s ∈ T, D3Mult.D3Inst.wt (p.m1 : ℂ) (p.m2 : ℂ) (p.m3 : ℂ) p.u2 p.u3 s :=' % (loc, LAY, gns))
                L.append('  fun delta P p hR hLf => %s.hcert_pair (fun Q => NECK1H.Cell.cellBase CSR HSR Q ∧ InBox %s.SC CSc HSc Q) memU'
                         % (cns, LAY))
                L.append('    (fun Q hQ => NECK1H.Cell.inBox_mono contP_%d hQ.2)' % loc)
                L.append('    (fun Q hQ => ⟨(hIn2 Q hQ.1).2.1, (hIn2 Q hQ.1).2.2.2.1, (hIn2 Q hQ.1).2.2.2.2.2.1, (hIn2 Q hQ.1).2.2.2.2.2.2⟩)')
                L.append('    (fun Q d s p hQ => hUuniq Q d s p hQ.1) tin_%d' % loc)
                L.append('    (fun Q hQ => by rw [NECK1.RowBridgeLN.LN2_m3v]; exact NECK1.M3PosLN2.cm3v_ne_box2 (hIn2 Q hQ.1).2.1.le '
                         '(hIn2 Q hQ.1).2.2.1 (hIn2 Q hQ.1).2.2.2.1.le (hIn2 Q hQ.1).2.2.2.2.1 (hIn2 Q hQ.1).2.2.2.2.2.1 '
                         '(hIn2 Q hQ.1).2.2.2.2.2.2)')
                L.append('    delta P p ⟨hR, hLf⟩')
                L.append('noncomputable def leaf_%d : UREC.LeafW 96 CHTail.LN.Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) :=' % loc)
                L.append('  UREC.LeafW.ofPairW2 ⟨%d, CSc, HSc, ez_%d⟩ (fun P => InBox %s.SC CSc HSc P) (fun _ _ h => h)' % (
                    recs[n]['cls'], loc, LAY))
                L.append('    (fun C H => NECK1H.Cell.boxInB C H CSc HSc) (fun _ _ h _ _ hP => NECK1H.Cell.inBox_mono h hP)')
                L.append('    %s.memTP hcertP_%d %s.hkill_pair %s.hdom_pair henc_%d' % (gns, loc, gns, gns, loc))
                L.append('')
            L += ['end %s.P%s' % (NS, nm), ''] + ['#print axioms %s.P%s.leaf_%d' % (NS, nm, recs[n]['loc']) for n in rs]
            with open(os.path.join(outd, 'P%s.lean' % nm), 'w') as f:
                f.write('\n'.join(L) + '\n')

        for nm, g, rs in chunks:
            if nm[0] != 'k':
                continue
            spec_nc = {'kinds': kopen, 'kmap': kmap}
            chs = set(recs[n]['leaf']['chart'] for n in rs)
            imps = ['UREC.KitWZ1', 'UREC.TinPinV1', 'UREC.C5KeyV1', 'UREC.C5SemV1', 'UREC.CrnSemV1', '%s.UReg' % NS]
            if 'E' in chs:
                imps.append('LB3W.Crn.GlueEV1')
            if any(recs[n]['leaf'].get('edivs') for n in rs):
                imps.append('NECK1B.Crn.GlueEDIVSV1')
            if 'H1' in chs:
                imps.append('LB3W.Crn.GlueH1V1')
            if 'C5hp' in chs:
                imps.append('LB3W.Crn.GlueC5hpV1')
            if 'C5hm' in chs:
                imps.append('LB3W.Crn.GlueC5hmV1')
            if 'C5rp' in chs or 'C5rm' in chs:
                imps.append('NECK1.Crn.GlueC5rV4KindsV1')
            if 'HXG' in chs:
                imps.append('UREC.HXGLeafWZV1')
            if 'Ses' in chs:
                imps += ['UREC.LNSes.MidLNSesV1k', 'UREC.LNSes.AdaptSesV1', 'UREC.LNSes.GlueSesV1']
            if 'NTep' in chs:
                imps += ['UREC.LNNT.MidLNNTepV1k', 'UREC.LNNT.AdaptNTepV1', 'UREC.LNNT.GlueNTepV1', 'UREC.LNNT.KeyNTepV1',
                         'UREC.LNNT.LeafNTV1', 'UREC.LNNT.PinNTV1'] + (['UREC.LNNT.PinNTCutV1'] if NTUNION else [])
            if any(is_ntep_h(recs[n]['leaf']) for n in rs):
                imps.append('KDNT.GlueNTepHV1')
            if any(is_ntep_b(recs[n_]['leaf']) for n_ in rs):
                imps.append('SEPX.RecV1')
            if 'Z4trp' in chs:
                imps += ['UREC.LNZ4.MidLNZ4tpV1k', 'UREC.LNZ4.AdaptZ4tpV1', 'UREC.LNZ4.GlueZ4tpV1', 'UREC.LNZ4.KeyZ4tpV1',
                         'UREC.LNZ4.LeafZ4tpV1', 'UREC.LNZ4.PinTRV1'] + (['UREC.LNZ4.PinTRCutV1'] if NTUNION else [])
            if 'C5Lp' in chs:
                imps += ['UREC.LNC5L.KindC5LV1', 'UREC.LNC5L.AdaptC5LV1', 'UREC.LNC5L.GlueC5LV1', 'UREC.LNC5L.KeyC5LV1',
                         'UREC.LNC5L.LeafC5LV1', 'UREC.LNC5L.PinC5LV1', 'UREC.LNC5L.PinC5LCutV1']
            if C5KEY:
                imps += ['UREC.LNC5L.KeyC5LV1']
            if 'NSep' in chs:
                imps += ['UREC.LNNS.MidLNNSepV6k', 'UREC.LNNS.AdaptNSepV1', 'UREC.LNNS.GlueNSepV1', 'UREC.LNNS.GlueNSepDomV1',
                         'UREC.LNNS.KeyNSepV1', 'UREC.LNNS.LeafNSV1', 'UREC.LNNT.KeyNTepV1', 'UREC.LNNT.PinNTV1', 'UREC.C5KeyV1'] + (['UREC.LNNS.KeySesNSV1'] if SESBLK else []) + (
                    ['UREC.LNNT.PinNTCutV1'] if NTUNION else [])
            if 'W0' in chs:
                imps += ['K1J1W.GenU1', 'K1J1W.K9U']
            imps.append('UREC.KeyUV1')
            if DEGKEY:
                imps.append('UREC.KeyDegV1')
                if 'Ses' in chs:
                    imps.append('UREC.LNSes.KeyDegSesV1')
            if SESBLK:
                imps.append('UREC.LNSes.KeyDSV1')
            if DEGX:
                imps.append('UREC.LNSes.KeyDXV1')
                if TIGHTX and chs & {'Ses', 'C5hp', 'C5hm'}:
                    imps.append('K1RK.KeyDivTV1')
            for n in rs:
                lm = recs[n]['leaf']['mod']
                imps += [lm, lm + 'Facts']
            L = ['import %s' % m for m in dict.fromkeys(imps)] + HDR + [
                '/-! # %s.K%s (dapT1b1; py/gen_urec_region_v7.py): corner chart leaves (E/H1/C5hp/C5hm/C5rp/C5rm) on base %d '
                'as UREC.LeafWZ over Rel_LN -/' % (NS, nm, g), '', 'namespace %s.K%s' % (NS, nm), '',
                'open PTM PTMCore1 CHTail.LC CHTail.GK CHTail.LN D3Mult.D3Inst NECK1.CellGlue3 NECK1.CellGlue4 NECK1.PinPow3 %s.UReg' % NS, '',
                'theorem hL : LayOK %s := hLR' % LAY,
                'noncomputable abbrev CSc : List ℤ := [%s]' % ', '.join('(%d : ℤ)' % v for v in bases[g][0]),
                'noncomputable abbrev HSc : List ℕ := [%s]' % ', '.join('(%d : ℕ)' % v for v in bases[g][1]), '']
            if 'HXG' in chs:
                L += ['theorem eFPU : NECK1.P1.KindsCrnHXV2.K_U1.FP = NECK1.P1.Kinds9V1.FP_U := rfl',
                      'theorem eFOU : NECK1.P1.KindsCrnHXV2.K_U1.FO = NECK1.P1.Kinds9V1.FO_U := rfl',
                      'theorem eFPF : NECK1.P1.KindsCrnHXV2.K_FHXG.FP = NECK1.P1.Kinds9V7.FP_FHX := rfl',
                      'theorem eFOF : NECK1.P1.KindsCrnHXV2.K_FHXG.FO = NECK1.P1.Kinds9V7.FO_FHX := rfl', '']
            lfs = []

            def collectK(t):
                if t[0] == 'lf':
                    lfs.append(t[1])
                else:
                    collectK(t[3])
                    collectK(t[4])
            collectK(stree[g])
            for n in rs:
                l, loc = recs[n]['leaf'], recs[n]['loc']
                st_ = len(L)
                ch, pp, lm, iF, jU = l['chart'], l['pp'], l['mod'], l['iF'], l['jU']
                kt = NC.kt_of(spec_nc, lm) if not l.get('pk') else None
                at = parse_atoms_h(NC, l['atoms'])
                pos = {(t_, o_): lv_ for (t_, o_, lv_) in at}
                t_, Fb, Ub, dU = rd_of(l)
                if l.get('pk'):
                    pk_ = l['pk']
                    L.append('noncomputable abbrev KU_%d : Kind := %s' % (loc, pk_['KU']))
                    L.append('noncomputable abbrev tU_%d : Tube := %s' % (loc, pk_['tU']))
                    L.append('noncomputable abbrev KF_%d : Kind := %s' % (loc, pk_['KF']))
                    L.append('noncomputable abbrev tF_%d : Tube := %s' % (loc, pk_['tF']))
                    L.append('theorem hD_%d : TubeFactsDC %s %s.CS %s.HS KU_%d tU_%d KF_%d tF_%d := %s' % (
                        loc, LAY, lm, lm, loc, loc, loc, loc, pk_['thm']))
                else:
                    L.append('noncomputable abbrev KU_%d : Kind := %s.getD (%s.TS.getD %d default).kind default' % (loc, kt, lm, jU))
                    L.append('noncomputable abbrev tU_%d : Tube := decTubeS %s (%s.TS.getD %d default)' % (loc, LAY, lm, jU))
                    L.append('noncomputable abbrev KF_%d : Kind := %s.getD (%s.TS.getD %d default).kind default' % (loc, kt, lm, iF))
                    L.append('noncomputable abbrev tF_%d : Tube := decTubeS %s (%s.TS.getD %d default)' % (loc, LAY, lm, iF))
                    L.append('theorem hD_%d : TubeFactsDC %s %s.CS %s.HS KU_%d tU_%d KF_%d tF_%d :=' % (loc, LAY, lm, lm, loc, loc, loc, loc))
                    L.append('  %s.dep_facts hL (i := %d) (j := %d) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)' % (l['fns'], iF, jU))
                L.append('theorem hG2_%d : tU_%d.cen.length = 2 := by decide +kernel' % (loc, loc))
                L.append('theorem hmF_%d : KF_%d.m = %d := by decide +kernel' % (loc, loc, 5 if ch in ('HXG', 'W0') else 6))
                L.append('theorem at_%d : tF_%d.atoms = %s := by decide +kernel' % (loc, loc, atoms_lean_h(NC, at)))
                for k_ in range(2):
                    L.append('theorem mkl_%d_%d : (mk %s (tU_%d.cen.getD %d (0, 0)).1 (tU_%d.cen.getD %d (0, 0)).2).2 = true := by decide +kernel' % (
                        loc, k_, LAY, loc, k_, loc, k_))

                if pp == -1 and l.get('tile'):
                    assert boxLNofNTB_py(list(region[0]), list(region[1]), list(l['gbox'][0]), list(l['gbox'][1]), list(bases[g][0]), list(bases[g][1])), ('tile LN hull', lm)
                    L.append('theorem hLNH_%d : UREC.PinNT.boxLNofNTB 96 CSR HSR %s.CS %s.HS CSc HSc = true := by decide +kernel' % (loc, lm, lm))
                    L.append('theorem hLN_%d : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox 96 %s.CS %s.HS (UREC.PinNT.ntPins P) → InBox 96 CSc HSc P :=' % (loc, lm, lm))
                    L.append('  fun P hR h => UREC.PinNT.inBox_of_ntPins hLNH_%d hR.2.1 hR.2.2 hR.1 h' % loc)
                elif pp == -3 and l.get('tile'):
                    assert boxLNofC5LB_py(list(region[0]), list(region[1]), list(l['gbox'][0]), list(l['gbox'][1]), list(bases[g][0]), list(bases[g][1])), ('C5Lp tile LN hull', lm)
                    L.append('theorem hLNH_%d : UREC.PinC5L.boxLNofC5LB 96 CSR HSR %s.CS %s.HS CSc HSc = true := by decide +kernel' % (loc, lm, lm))
                    L.append('theorem hLN_%d : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox 96 %s.CS %s.HS (UREC.PinC5L.c5lPins P) → InBox 96 CSc HSc P :=' % (loc, lm, lm))
                    L.append('  fun P hR h => UREC.PinC5L.inBox_of_c5lPins hLNH_%d hR.2.1 hR.2.2 hR.1 h' % loc)
                    gce_, ghe_ = recs[n]['gbase']
                    L.append('noncomputable abbrev CG1_%d : List ℤ := [%s]' % (loc, ', '.join('(%d : ℤ)' % v for v in gce_)))
                    L.append('noncomputable abbrev HG1_%d : List ℕ := [%s]' % (loc, ', '.join('(%d : ℕ)' % v for v in ghe_)))
                    L.append('theorem hpinB_%d : UREC.PinC5L.boxC5LInB 96 CSc HSc CG1_%d HG1_%d = true := by decide +kernel' % (loc, loc, loc))
                    L.append('theorem hivb_%d : ivB (ivOf CG1_%d HG1_%d) = true := by decide +kernel' % (loc, loc, loc))
                elif pp == -2 and l.get('tile'):
                    assert boxLNofTRB_py(list(region[0]), list(region[1]), list(l['gbox'][0]), list(l['gbox'][1]), list(bases[g][0]), list(bases[g][1])), ('TR tile LN hull', lm)
                    L.append('theorem hLNH_%d : UREC.PinTR.boxLNofTRB 96 CSR HSR %s.CS %s.HS CSc HSc = true := by decide +kernel' % (loc, lm, lm))
                    L.append('theorem hLN_%d : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox 96 %s.CS %s.HS (UREC.PinTR.trPins P) → InBox 96 CSc HSc P :=' % (loc, lm, lm))
                    L.append('  fun P hR h => UREC.PinTR.inBox_of_trPins hLNH_%d hR.2.1 hR.2.2 hR.1 h' % loc)
                elif pp == -1:
                    L.append('theorem hpinLeaf_%d : UREC.PinNT.boxNTInB 96 CSc HSc %s.CS %s.HS = true := by decide +kernel' % (loc, lm, lm))
                elif pp == -2:
                    assert boxTRInB_py(list(bases[g][0]), list(bases[g][1]), list(l['gbox'][0]), list(l['gbox'][1])), ('z4 leaf transport', lm)
                    L.append('theorem hpinLeaf_%d : UREC.PinTR.boxTRInB 96 CSc HSc %s.CS %s.HS = true := by decide +kernel' % (loc, lm, lm))
                elif pp > 1:
                    gce, ghe = recs[n]['gbase']
                    L.append('noncomputable abbrev CE1_%d : List ℤ := [%s]' % (loc, ', '.join('(%d : ℤ)' % v for v in gce)))
                    L.append('noncomputable abbrev HE1_%d : List ℕ := [%s]' % (loc, ', '.join('(%d : ℕ)' % v for v in ghe)))
                    L.append('theorem hpinE1_%d : UREC.C5Key.boxPinInB 96 %d CSc HSc CE1_%d HE1_%d = true := by decide +kernel' % (loc, pp, loc, loc))
                    L.append('theorem hpinLeaf_%d : UREC.C5Key.boxPinInB 96 %d CSc HSc %s.CS %s.HS = true := by decide +kernel' % (loc, pp, lm, lm))
                else:
                    L.append('theorem contK_%d : NECK1H.Cell.boxInB CSc HSc %s.CS %s.HS = true := by decide' % (loc, lm, lm))

                for b in lfs:
                    j = sl_id[(tuple(b[0]), tuple(b[1]))]
                    if pp == -1:
                        gb = nt_gbox_cut(b, l['gbox']) if l.get('tile') else nt_gbox(b, l['gbox'])
                        L.append('noncomputable abbrev CSG_%d_%d : List ℤ := [%s]' % (loc, j, ', '.join('(%d : ℤ)' % v for v in gb[0])))
                        L.append('noncomputable abbrev HSG_%d_%d : List ℕ := [%s]' % (loc, j, ', '.join('(%d : ℕ)' % v for v in gb[1])))
                        L.append('theorem hboxG_%d_%d : boxB %s CSG_%d_%d HSG_%d_%d = true := by decide +kernel' % (loc, j, LAY, loc, j, loc, j))
                        if l.get('tile'):
                            L.append('theorem hcutG_%d_%d : UREC.PinNT.boxNTCutB 96 CSB%d HSB%d %s.CS %s.HS CSG_%d_%d HSG_%d_%d = true := by decide +kernel' % (
                                loc, j, j, j, lm, lm, loc, j, loc, j))
                        else:
                            L.append('theorem hpinG_%d_%d : UREC.PinNT.boxNTInB 96 CSB%d HSB%d CSG_%d_%d HSG_%d_%d = true := by decide +kernel' % (
                                loc, j, j, j, loc, j, loc, j))
                        b_arg = 'CSG_%d_%d HSG_%d_%d' % (loc, j, loc, j)
                    elif pp == -3:
                        gb = c5l_gbox_cut(b, l['gbox'])
                        L.append('noncomputable abbrev CSG_%d_%d : List ℤ := [%s]' % (loc, j, ', '.join('(%d : ℤ)' % v for v in gb[0])))
                        L.append('noncomputable abbrev HSG_%d_%d : List ℕ := [%s]' % (loc, j, ', '.join('(%d : ℕ)' % v for v in gb[1])))
                        L.append('theorem hboxG_%d_%d : boxB %s CSG_%d_%d HSG_%d_%d = true := by decide +kernel' % (loc, j, LAY, loc, j, loc, j))
                        L.append('theorem hcutG_%d_%d : UREC.PinC5L.boxC5LCutB 96 CSB%d HSB%d %s.CS %s.HS CSG_%d_%d HSG_%d_%d = true := by decide +kernel' % (
                            loc, j, j, j, lm, lm, loc, j, loc, j))
                        b_arg = 'CSG_%d_%d HSG_%d_%d' % (loc, j, loc, j)
                    elif pp == -2:
                        gb = tr_gbox_cut(b, l['gbox']) if l.get('tile') else tr_gbox(b, l['gbox'])
                        L.append('noncomputable abbrev CSG_%d_%d : List ℤ := [%s]' % (loc, j, ', '.join('(%d : ℤ)' % v for v in gb[0])))
                        L.append('noncomputable abbrev HSG_%d_%d : List ℕ := [%s]' % (loc, j, ', '.join('(%d : ℕ)' % v for v in gb[1])))
                        L.append('theorem hboxG_%d_%d : boxB %s CSG_%d_%d HSG_%d_%d = true := by decide +kernel' % (loc, j, LAY, loc, j, loc, j))
                        if l.get('tile'):
                            L.append('theorem hcutG_%d_%d : UREC.PinTR.boxTRCutB 96 CSB%d HSB%d %s.CS %s.HS CSG_%d_%d HSG_%d_%d = true := by decide +kernel' % (
                                loc, j, j, j, lm, lm, loc, j, loc, j))
                        else:
                            L.append('theorem hpinG_%d_%d : UREC.PinTR.boxTRInB 96 CSB%d HSB%d CSG_%d_%d HSG_%d_%d = true := by decide +kernel' % (
                                loc, j, j, j, loc, j, loc, j))
                        b_arg = 'CSG_%d_%d HSG_%d_%d' % (loc, j, loc, j)
                    elif pp > 1:
                        gb = g_box_for_e_box(b, pp, l['gbox'])
                        L.append('noncomputable abbrev CSG_%d_%d : List ℤ := [%s]' % (loc, j, ', '.join('(%d : ℤ)' % v for v in gb[0])))
                        L.append('noncomputable abbrev HSG_%d_%d : List ℕ := [%s]' % (loc, j, ', '.join('(%d : ℕ)' % v for v in gb[1])))
                        L.append('theorem hboxG_%d_%d : boxB %s CSG_%d_%d HSG_%d_%d = true := by decide +kernel' % (loc, j, LAY, loc, j, loc, j))
                        L.append('theorem hpinG_%d_%d : UREC.C5Key.boxPinInB 96 %d CSB%d HSB%d CSG_%d_%d HSG_%d_%d = true := by decide +kernel' % (
                            loc, j, pp, j, j, loc, j, loc, j))
                        b_arg = 'CSG_%d_%d HSG_%d_%d' % (loc, j, loc, j)
                    else:
                        b_arg = 'CSB%d HSB%d' % (j, j)
                    for k_ in range(2):
                        c, rho = subd(lm, b, k_)
                        L.append('theorem sdkl_%d_%d_%d : SPSP1.D3PTM.subDiscK %s (tU_%d.cen.getD %d (0, 0)) %s.CS %s.HS %s (%d, %d) %d = true := by decide +kernel' % (
                            loc, j, k_, LAY, loc, k_, lm, lm, b_arg, c[0], c[1], rho))
                        L.append('theorem sdl_%d_%d_%d : SPSP1.D3PTM.subDiscB %s (tU_%d.cen.getD %d (0, 0)) %s.CS %s.HS %s (%d, %d) %d = true := SPSP1.D3PTM.subDiscK_imp sdkl_%d_%d_%d' % (
                            loc, j, k_, LAY, loc, k_, lm, lm, b_arg, c[0], c[1], rho, loc, j, k_))

                def atK(b, hname, loc=loc, lm=lm, pp=pp, tile=bool(l.get('tile'))):
                    j = sl_id[(tuple(b[0]), tuple(b[1]))]
                    (c0, r0), (c1, r1) = subd(lm, b, 0), subd(lm, b, 1)
                    (C0, rc0), (C1, rc1) = regc(b, 0), regc(b, 1)
                    if pp == -1:
                        return ('UREC.TinPin.hTinAtU2 hL rfl hD_%d hG2_%d hboxG_%d_%d hbox_B%d hmc (%d, %d) (%d, %d) (%d, %d) (%d, %d) %d %d %d %d '
                                'mkl_%d_0 mkl_%d_1 sdl_%d_%d_0 sdl_%d_%d_1 mkc_0 mkc_1 sdc_B%d_0 sdc_B%d_1 (by decide +kernel) (by decide +kernel) '
                                'P (UREC.PinNT.ntPins P) (%s) %s hR.2.1 hR.2.2 z hz.1 hz.2.1' % (
                                    loc, loc, loc, j, j, c0[0], c0[1], c1[0], c1[1], C0[0], C0[1], C1[0], C1[1], r0, r1, rc0, rc1,
                                    loc, loc, loc, j, loc, j, j, j,
                                    (('UREC.PinNT.inBox_ntPins_cut hcutG_%d_%d hR.2.1 hR.2.2 %s hz.1' % (loc, j, hname)) if tile else
                                     ('UREC.PinNT.inBox_ntPins_of_boxNTInB hpinG_%d_%d hR.2.1 hR.2.2 %s' % (loc, j, hname))), hname))
                    if pp == -3:
                        return ('UREC.TinPin.hTinAtU2 hL rfl hD_%d hG2_%d hboxG_%d_%d hbox_B%d hmc (%d, %d) (%d, %d) (%d, %d) (%d, %d) %d %d %d %d '
                                'mkl_%d_0 mkl_%d_1 sdl_%d_%d_0 sdl_%d_%d_1 mkc_0 mkc_1 sdc_B%d_0 sdc_B%d_1 (by decide +kernel) (by decide +kernel) '
                                'P (UREC.PinC5L.c5lPins P) (UREC.PinC5L.inBox_c5lPins_cut hcutG_%d_%d hR.2.1 hR.2.2 %s hz.1) %s hR.2.1 hR.2.2 z hz.1 hz.2.1' % (
                                    loc, loc, loc, j, j, c0[0], c0[1], c1[0], c1[1], C0[0], C0[1], C1[0], C1[1], r0, r1, rc0, rc1,
                                    loc, loc, loc, j, loc, j, j, j, loc, j, hname, hname))
                    if pp == -2:
                        return ('UREC.TinPin.hTinAtU2 hL rfl hD_%d hG2_%d hboxG_%d_%d hbox_B%d hmc (%d, %d) (%d, %d) (%d, %d) (%d, %d) %d %d %d %d '
                                'mkl_%d_0 mkl_%d_1 sdl_%d_%d_0 sdl_%d_%d_1 mkc_0 mkc_1 sdc_B%d_0 sdc_B%d_1 (by decide +kernel) (by decide +kernel) '
                                'P (UREC.PinTR.trPins P) (%s) %s hR.2.1 hR.2.2 z hz.1 hz.2.1' % (
                                    loc, loc, loc, j, j, c0[0], c0[1], c1[0], c1[1], C0[0], C0[1], C1[0], C1[1], r0, r1, rc0, rc1,
                                    loc, loc, loc, j, loc, j, j, j,
                                    (('UREC.PinTR.inBox_trPins_cut hcutG_%d_%d hR.2.1 hR.2.2 %s hz.1' % (loc, j, hname)) if tile else
                                     ('UREC.PinTR.inBox_trPins_of_boxTRInB hpinG_%d_%d hR.2.1 hR.2.2 %s' % (loc, j, hname))), hname))
                    if pp > 1:
                        return ('UREC.TinPin.hTinAtU2 hL rfl hD_%d hG2_%d hboxG_%d_%d hbox_B%d hmc (%d, %d) (%d, %d) (%d, %d) (%d, %d) %d %d %d %d '
                                'mkl_%d_0 mkl_%d_1 sdl_%d_%d_0 sdl_%d_%d_1 mkc_0 mkc_1 sdc_B%d_0 sdc_B%d_1 (by decide +kernel) (by decide +kernel) '
                                'P (gPins %d P) (UREC.C5Key.inBox_gPins_of_boxPinInB (by omega) hpinG_%d_%d hR.2.1.le %s) %s hR.2.1 hR.2.2 z hz.1 hz.2.1' % (
                                    loc, loc, loc, j, j, c0[0], c0[1], c1[0], c1[1], C0[0], C0[1], C1[0], C1[1], r0, r1, rc0, rc1,
                                    loc, loc, loc, j, loc, j, j, j, pp, loc, j, hname, hname))
                    return ('UREC.PairKey.hTinAtU hL rfl hD_%d hG2_%d hbox_B%d hmc (%d, %d) (%d, %d) (%d, %d) (%d, %d) %d %d %d %d '
                            'mkl_%d_0 mkl_%d_1 sdl_%d_%d_0 sdl_%d_%d_1 mkc_0 mkc_1 sdc_B%d_0 sdc_B%d_1 (by decide +kernel) (by decide +kernel) '
                            'P %s hR.2.1 hR.2.2 z hz.1 hz.2.1' % (
                                loc, loc, j, c0[0], c0[1], c1[0], c1[1], C0[0], C0[1], C1[0], C1[1], r0, r1, rc0, rc1,
                                loc, loc, loc, j, loc, j, j, j, hname))

                def proofK(t, hname, ind):
                    if t[0] == 'lf':
                        return ['%sexact %s' % (ind, atK(t[1], hname))]
                    jb = sl_id[(tuple(t[2][0]), tuple(t[2][1]))]
                    h2 = 'h%d' % len(ind)
                    out = ['%srcases UREC.TinS.inBox_split2 %d hsplit_B%d_a%d %s with %s | %s' % (ind, t[1], jb, t[1], hname, h2, h2)]
                    s1 = proofK(t[3], h2, ind + '  ')
                    out.append('%s· ' % ind + s1[0].lstrip())
                    out += s1[1:]
                    s2 = proofK(t[4], h2, ind + '  ')
                    out.append('%s· ' % ind + s2[0].lstrip())
                    out += s2[1:]
                    return out
                pt_expr = '(gPins %d P)' % pp if pp > 1 else ('(UREC.PinNT.ntPins P)' if pp == -1 else ('(UREC.PinTR.trPins P)' if pp == -2 else ('(UREC.PinC5L.c5lPins P)' if pp == -3 else 'P')))
                L.append('theorem hTin_%d : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox 96 CSc HSc P → ∀ z, '
                         'NECK1H.GlueOP.memTL %s %s.CS %s.HS KU_%d tU_%d KF_%d tF_%d %s z → memU P (ucInv_LN P (z 0, z 1)) := by' % (
                             loc, LAY, lm, lm, loc, loc, loc, loc, pt_expr))
                L.append('  intro P hR hLf z hz')
                L += proofK(stree[g], 'hLf', '  ')
                if ch == 'W0':
                    assert DEGKEY and SESBLK and DEGX and not any(ez[n]), ('W0 record', lm, iF)
                    kd_ = RB5.dec_tubeS(ly, load_leaf_ts(roots, lm, tsc)[iF])['kind']
                    if ('ge', 2) not in pos or ('ge', 3) not in pos:
                        raise SystemExit('W0 record %s / %d: marked zero (x = 0 or y = 0), needs the final form with allowances' % (lm, iF))
                    pg_ = {28: 'WK', 29: 'WR'}[kd_]
                    Vb = G2.base(ly, dU['cen'][1], dU['rad'][1])
                    L.append('noncomputable abbrev hF_%d : List (ℤ × ℤ × ℕ) := [%s]' % (loc, ', '.join('(%d, %d, %d)' % x for x in Fb[:5])))
                    L.append('theorem hFb_%d : UREC.PairKey.hullB %s tF_%d hF_%d = true := by decide +kernel' % (loc, LAY, loc, loc))
                    for k_, nm_, B_ in ((0, 'hUb', Ub), (1, 'hVb', Vb)):
                        L.append('theorem %s_%d : baseB %s (tU_%d.cen.getD %d (0, 0)) (tU_%d.rad.getD %d 0) (%d) (%d) %d = true := by decide +kernel' % (nm_, loc, LAY, loc, k_, loc, k_, B_[0], B_[1], B_[2]))
                    for nm_, ez_ in (('ezd', ezd), ('ezs', ezs), ('ezx', ezx)):
                        L.append('noncomputable def %s_%d : List (Option DZ) := [%s]' % (nm_, loc, ', '.join(G5.zlit(Z) for Z in ez_[n])))
                    L.append('noncomputable def dat_%d : K1J1W.GenU.RecD %s :=' % (loc, LAY))
                    L.append('  K1J1W.GenU.RecD.of%s ⟨%s.CS, %s.HS, KU_%d, tU_%d, KF_%d, tF_%d, rfl, hL, by decide, %s.box_ok, hG2_%d, rfl, rfl, rfl, rfl, hmF_%d, hD_%d⟩ rfl rfl (by decide +kernel)' % (
                        pg_, lm, lm, loc, loc, loc, loc, lm, loc, loc, loc))
                    L.append('noncomputable def leaf_%d : UREC.LeafWZ 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) :=' % loc)
                    L.append('  K1J1W.GenU.RecD.leaf dat_%d %d CSc HSc contK_%d hTin_%d hUuniq' % (loc, recs[n]['cls'], loc, loc))
                    L.append('noncomputable def lfx_%d : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDX.kapDX :=' % loc)
                    L.append('  K1J1W.GenU.RecD.dx dat_%d %d CSc HSc contK_%d hTin_%d hUuniq hF_%d (by decide) (by show hF_%d.length ≤ KF_%d.m; rw [hmF_%d]; decide) hFb_%d' % (
                        loc, recs[n]['cls'], loc, loc, loc, loc, loc, loc, loc))
                    L.append('    (%d, %d, %d) (%d, %d, %d) (by show 2 ≤ tU_%d.cen.length; rw [hG2_%d]) hUb_%d hVb_%d (by decide) (by decide +kernel) ezd_%d ezs_%d ezx_%d' % (
                        Ub[0], Ub[1], Ub[2], Vb[0], Vb[1], Vb[2], loc, loc, loc, loc, loc, loc, loc))
                    L.append('    (by decide +kernel) (by decide +kernel) (by decide +kernel)')
                    if C5KEY:
                        L.append('noncomputable def lfc_%d : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.LNC5L.KeyC5L.kapDC5 :=' % loc)
                        L.append('  UREC.LNC5L.KeyC5L.LeafWZK.ofKC5_none lfx_%d' % loc)
                    L.append('')
                    continue

                if ch == 'HXG':
                    L.append('noncomputable def rd_%d : NECK1.CellGlue3.RD := ⟨6, [%s], (%d, %d, %d)⟩' % (loc, ', '.join('(%d, %d, %d)' % x for x in Fb), Ub[0], Ub[1], Ub[2]))
                    L.append('theorem hrd_%d : NECK1.CellGlue3.recB %s KF_%d tU_%d tF_%d rd_%d = true := by decide +kernel' % (loc, LAY, loc, loc, loc, loc))
                    L.append('theorem hsep_%d : NECK1.CellGlue3.DQ.sep (NECK1.CellGlue3.rdF %s.SC rd_%d 0) (NECK1.CellGlue3.DQ.pt 0 0) = true := by decide +kernel' % (loc, LAY, loc))
                    L.append('noncomputable def ez_%d : List (Option DZ) := [%s]' % (loc, ', '.join(G5.zlit(Z) for Z in ez[n])))
                    L.append('theorem hi_%d : NECK1.CellGlue4.inclAll (NECK1.CellGlue4.kapEnc4 %s.SC (NECK1.CellGlue3.ivOf CSc HSc) rd_%d) ez_%d = true := by decide +kernel' % (loc, LAY, loc, loc))
                elif ch in ('NTep', 'NSep'):

                    assert not any(ez[n]), ('NTep record with kapC4 discs', lm, iF)
                    L.append('noncomputable abbrev hF_%d : List (ℤ × ℤ × ℕ) := [%s]' % (loc, ', '.join('(%d, %d, %d)' % x for x in Fb[:6])))
                    L.append('theorem hFb_%d : UREC.PairKey.hullB %s tF_%d hF_%d = true := by decide +kernel' % (loc, LAY, loc, loc))
                    L.append('theorem henc_%d : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox 96 CSc HSc P → ∀ (u2 u3 : ℂ) (X : D3Sol), '
                             'NECK1H.GlueOP.memTL %s %s.CS %s.HS KU_%d tU_%d KF_%d tF_%d (UREC.PinNT.ntPins P) (lnNTepKind.zOf P u2 u3 X) → '
                             '∀ m, encMemZ (([] : List (Option DZ)).getD m none) (kapC4 m P u2 u3 X) :=' % (loc, LAY, lm, lm, loc, loc, loc, loc))
                    if ch == 'NSep':
                        L[-1] = L[-1].replace('(lnNTepKind.zOf P u2 u3 X)', '(lnNSepKind.zOf (NECK1.PinPow3.phiC5 3 P) u2 u3 X)')
                    L.append('  fun _ _ _ _ _ _ _ m => by rw [List.getD_eq_default _ _ (by simp)]; trivial')
                elif ch == 'C5Lp':
                    assert not any(ez[n]), ('C5Lp record with kapC4 discs', lm, iF)
                    L.append('noncomputable abbrev hF_%d : List (ℤ × ℤ × ℕ) := [%s]' % (loc, ', '.join('(%d, %d, %d)' % x for x in Fb[:6])))
                    L.append('theorem hFb_%d : UREC.PairKey.hullB %s tF_%d hF_%d = true := by decide +kernel' % (loc, LAY, loc, loc))
                    L.append('theorem henc_%d : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox 96 CSc HSc P → ∀ (u2 u3 : ℂ) (X : D3Sol), '
                             'NECK1H.GlueOP.memTL %s %s.CS %s.HS KU_%d tU_%d KF_%d tF_%d (UREC.PinC5L.c5lPins P) (UREC.LNC5L.lnC5LpKind.zOf P u2 u3 X) → '
                             '∀ m, encMemZ (([] : List (Option DZ)).getD m none) (kapC4 m P u2 u3 X) :=' % (loc, LAY, lm, lm, loc, loc, loc, loc))
                    L.append('  fun _ _ _ _ _ _ _ m => by rw [List.getD_eq_default _ _ (by simp)]; trivial')
                elif ch == 'Z4trp':
                    assert not any(ez[n]), ('Z4trp record with kapC4 discs', lm, iF)
                    L.append('noncomputable abbrev hF_%d : List (ℤ × ℤ × ℕ) := [%s]' % (loc, ', '.join('(%d, %d, %d)' % x for x in Fb[:6])))
                    L.append('theorem hFb_%d : UREC.PairKey.hullB %s tF_%d hF_%d = true := by decide +kernel' % (loc, LAY, loc, loc))
                    L.append('theorem henc_%d : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox 96 CSc HSc P → ∀ (u2 u3 : ℂ) (X : D3Sol), '
                             'NECK1H.GlueOP.memTL %s %s.CS %s.HS KU_%d tU_%d KF_%d tF_%d (UREC.PinTR.trPins P) (lnZ4tpKind.zOf P u2 u3 X) → '
                             '∀ m, encMemZ (([] : List (Option DZ)).getD m none) (kapC4 m P u2 u3 X) :=' % (loc, LAY, lm, lm, loc, loc, loc, loc))
                    L.append('  fun _ _ _ _ _ _ _ m => by rw [List.getD_eq_default _ _ (by simp)]; trivial')
                elif ch == 'Ses':

                    assert not any(ez[n]), ('Ses record with kapC4 discs', lm, iF)
                    L.append('noncomputable abbrev hF_%d : List (ℤ × ℤ × ℕ) := [%s]' % (loc, ', '.join('(%d, %d, %d)' % x for x in (Fb[:6] if SESBLK else Fb[:4]))))
                    L.append('theorem hFb_%d : UREC.PairKey.hullB %s tF_%d hF_%d = true := by decide +kernel' % (loc, LAY, loc, loc))
                    L.append('theorem henc_%d : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox 96 CSc HSc P → ∀ (u2 u3 : ℂ) (X : D3Sol), '
                             'NECK1H.GlueOP.memTL %s %s.CS %s.HS KU_%d tU_%d KF_%d tF_%d P (lnSesKind.zOf P u2 u3 X) → '
                             '∀ m, encMemZ (([] : List (Option DZ)).getD m none) (kapC4 m P u2 u3 X) :=' % (loc, LAY, lm, lm, loc, loc, loc, loc))
                    L.append('  fun _ _ _ _ _ _ _ m => by rw [List.getD_eq_default _ _ (by simp)]; trivial')
                else:

                    L.append('noncomputable abbrev hF_%d : List (ℤ × ℤ × ℕ) := [%s]' % (loc, ', '.join('(%d, %d, %d)' % x for x in (Fb[:6] if DEGX else Fb[:4]))))
                    L.append('theorem hFb_%d : UREC.PairKey.hullB %s tF_%d hF_%d = true := by decide +kernel' % (loc, LAY, loc, loc))
                    L.append('noncomputable def ez_%d : List (Option DZ) := [%s]' % (loc, ', '.join(G5.zlit(Z) for Z in ez[n])))
                    enc_map = {'E': ('UREC.CrnSem.encE', 'UREC.CrnSem.rawEnc_E', 'lnEKind', 'CSc HSc'),
                               'H1': ('UREC.CrnSem.encH1', 'UREC.CrnSem.rawEnc_H1', 'lnH1Kind', 'CSc HSc'),
                               'C5hp': ('UREC.C5Key.encC5h', 'UREC.C5Key.rawEnc_C5hp', 'lnC5hpKind', 'CE1_%d HE1_%d' % (loc, loc)),
                               'C5hm': ('UREC.C5Key.encC5h', 'UREC.C5Key.rawEnc_C5hm', 'lnC5hmKind', 'CE1_%d HE1_%d' % (loc, loc)),
                               'C5rp': ('UREC.C5Key.encC5rp', 'UREC.C5Key.rawEnc_C5rp', 'lnC5rpKind', 'CE1_%d HE1_%d' % (loc, loc)),
                               'C5rm': ('UREC.C5Key.encC5rm', 'UREC.C5Key.rawEnc_C5rm', 'lnC5rmKind', 'CE1_%d HE1_%d' % (loc, loc))}
                    enc_fn, raw_fn, kd_nm, iv_boxes = enc_map[ch]
                    L.append('theorem hi_%d : inclAll (%s (ivOf %s) (UREC.PairKey.fD 96 hF_%d 0) (UREC.PairKey.fD 96 hF_%d 1) '
                             '(UREC.PairKey.fD 96 hF_%d 2) (UREC.PairKey.fD 96 hF_%d 3)) ez_%d = true := by decide +kernel' % (
                                 loc, enc_fn, iv_boxes, loc, loc, loc, loc, loc))
                    zof_pt = '(phiC5 %d P)' % pp if pp > 1 else 'P'
                    L.append('theorem henc_%d : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox 96 CSc HSc P → ∀ (u2 u3 : ℂ) (X : D3Sol), '
                             'NECK1H.GlueOP.memTL %s %s.CS %s.HS KU_%d tU_%d KF_%d tF_%d %s (%s.zOf %s u2 u3 X) → '
                             '∀ m, encMemZ (ez_%d.getD m none) (kapC4 m P u2 u3 X) := by' % (
                                 loc, LAY, lm, lm, loc, loc, loc, loc, pt_expr, kd_nm, zof_pt, loc))
                    L.append('  refine UREC.C5Key.henc_of_rawEnc (by decide) hi_%d (fun P hR hLf u2 u3 X hz => ?_)' % loc)
                    if pp > 1:
                        L.append('  have hgPos : 0 < gPins %d P 0 := by rw [gPins_0]; exact kthRoot_pos hR.2.1' % pp)
                        L.append('  have hI : IvMem (ivOf CE1_%d HE1_%d) (gPins %d P) := ivMem_of_cellBase (by decide) ⟨UREC.C5Key.inBox_gPins_of_boxPinInB (by omega) hpinE1_%d hR.2.1.le hLf, hgPos, hR.2.2⟩' % (
                            loc, loc, pp, loc))
                        L.append('  have he : P 0 = (gPins %d P 0) ^ %d := by rw [gPins_0, kthRoot_pow (by norm_num) hR.2.1.le]' % (pp, pp))
                        L.append('  exact %s hL %s.box_ok hF_%d (by decide) (by show hF_%d.length ≤ KF_%d.m; rw [hmF_%d]; decide) hFb_%d (ivOf CE1_%d HE1_%d) hI he rfl rfl hz' % (
                            raw_fn, lm, loc, loc, loc, loc, loc, loc, loc))
                    else:
                        L.append('  have hI : IvMem (ivOf CSc HSc) P := ivMem_of_cellBase (by decide) ⟨hLf, hR.2.1, hR.2.2⟩')
                        L.append('  exact %s hL %s.box_ok hF_%d (by decide) (by show hF_%d.length ≤ KF_%d.m; rw [hmF_%d]; decide) hFb_%d (ivOf CSc HSc) hI hz' % (
                            raw_fn, lm, loc, loc, loc, loc, loc))

                emitted_at = {}

                def geK(o):
                    if ('ge', o) not in pos:
                        raise SystemExit('%s record %s / %d: atom ge out %d missing (%s)' % (ch, lm, iF, o, l['atoms']))
                    nm_a = 'a_%d_g%d' % (loc, o)
                    if nm_a not in emitted_at:
                        emitted_at[nm_a] = True
                        L.append('theorem %s : KA.ge (.out %d) %d ∈ tF_%d.atoms := by rw [at_%d]; decide' % (nm_a, o, pos[('ge', o)], loc, loc))
                    return '(by norm_num : 0 < %d)' % pos[('ge', o)], nm_a

                sideK = 'rfl rfl rfl hmF_%d (by decide) hG2_%d hD_%d' % (loc, loc, loc)
                if ch in ('C5hp', 'C5hm'):
                    gmod = 'LB3W.Crn.Glue%sV1' % ch
                    if ('ge', 0) in pos and ('ge', 1) in pos:
                        (p0, a0), (p1, a1), (p4, a4), (p5, a5), (p6, a6), (p7, a7) = geK(0), geK(1), geK(4), geK(5), geK(6), geK(7)
                        kcall = '%s.hkill_K1 %s %s %s %s %s %s %s %s %s %s %s %s %s' % (gmod, sideK, p0, p1, p4, p5, p6, p7, a0, a1, a4, a5, a6, a7)
                    elif ('ge', 2) in pos and ('ge', 3) in pos:
                        (p2, a2), (p3, a3), (p4, a4), (p5, a5), (p6, a6), (p7, a7) = geK(2), geK(3), geK(4), geK(5), geK(6), geK(7)
                        kcall = '%s.hkill_K2 %s %s %s %s %s %s %s %s %s %s %s %s %s' % (gmod, sideK, p2, p3, p4, p5, p6, p7, a2, a3, a4, a5, a6, a7)
                    else:
                        raise SystemExit('%s record %s / %d: no K1/K2 route' % (ch, lm, iF))
                    (p4, a4), (p5, a5), (p8, a8), (p9, a9), (p10, a10) = geK(4), geK(5), geK(8), geK(9), geK(10)
                    (p6, a6), (p7, a7) = geK(6), geK(7)
                    dcall = '%s.hdom %s %s %s %s %s %s %s %s %s %s %s' % (gmod, sideK, p4, p5, p8, p9, p10, a4, a5, a8, a9, a10)
                    tcall = '%s.hTnz %s %s %s %s %s' % (gmod, sideK, p6, p7, a6, a7)
                    L.append('noncomputable def leaf_%d : UREC.LeafWZ 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) :=' % loc)
                    L.append('  UREC.C5Key.LeafWZ.ofPinPowZk (k := 2) (by norm_num) (K := %s) (fun delta => %s_okLU (delta := delta) (mu0 := 0)) rfl (fun _ _ => rfl) '
                             'UREC.C5Sem.zero_congr_%s hmF_%d %d CSc HSc ez_%d (fun P => InBox 96 CSc HSc P) (fun _ _ h => h) '
                             '(fun C H => NECK1H.Cell.boxInB C H CSc HSc) (fun _ _ h _ _ hP => NECK1H.Cell.inBox_mono h hP)' % (kd_nm, kd_nm, ch, loc, recs[n]['cls'], loc))
                    L.append('    (fun P hR hLf => UREC.C5Sem.hTex_%s rfl (by decide) rfl rfl hG2_%d rfl rfl hmF_%d hD_%d P hR.2.1.le (UREC.C5Key.inBox_gPins_of_boxPinInB (by omega) hpinLeaf_%d hR.2.1.le hLf))' % (ch, loc, loc, loc, loc))
                    L.append('    hTin_%d' % loc)
                    L.append('    (fun P hR _ u2 u3 X hz => by have hgPos : 0 < gPins 2 P 0 := (by rw [gPins_0]; exact kthRoot_pos hR.2.1); rw [← UREC.C5Key.PeC5_gPins hR.2.1.le] at hz; exact %s (gPins 2 P) hgPos u2 u3 X hz)' % tcall)
                    L.append('    (fun P hR _ z hz hz0 => by have hgPos : 0 < gPins 2 P 0 := (by rw [gPins_0]; exact kthRoot_pos hR.2.1); rw [← UREC.C5Key.PeC5_gPins hR.2.1.le] at hz0 ⊢; exact %s (gPins 2 P) hgPos z hz hz0)' % kcall)
                    L.append('    (fun P hR _ z hz _ => by have hgPos : 0 < gPins 2 P 0 := (by rw [gPins_0]; exact kthRoot_pos hR.2.1); rw [← UREC.C5Key.PeC5_gPins hR.2.1.le]; exact %s (gPins 2 P) hgPos z hz)' % dcall)
                    L.append('    henc_%d hUuniq' % loc)
                elif ch in ('C5rp', 'C5rm'):
                    pf = 'p_' if ch == 'C5rp' else 'm_'
                    if ('ge', 0) in pos and ('ge', 1) in pos:
                        (p0, a0), (p1, a1) = geK(0), geK(1)
                        kcall = 'NECK1.Crn.GlueC5rV4K.%shkill_K1 %s %s %s %s %s' % (pf, sideK, p0, p1, a0, a1)
                    elif ('ge', 2) in pos and ('ge', 3) in pos:
                        (p2, a2), (p3, a3) = geK(2), geK(3)
                        kcall = 'NECK1.Crn.GlueC5rV4K.%shkill_K2 %s %s %s %s %s' % (pf, sideK, p2, p3, a2, a3)
                    else:
                        raise SystemExit('%s record %s / %d: no K1/K2 route' % (ch, lm, iF))
                    (p4, a4), (p5, a5), (p8, a8), (p9, a9) = geK(4), geK(5), geK(8), geK(9)
                    (p6, a6), (p7, a7) = geK(6), geK(7)
                    dcall = 'NECK1.Crn.GlueC5rV4K.%shdom %s %s %s %s %s %s %s %s %s' % (pf, sideK, p4, p5, p8, p9, a4, a5, a8, a9)
                    tcall = 'NECK1.Crn.GlueC5rV4K.%shTnz %s %s %s %s %s' % (pf, sideK, p6, p7, a6, a7)
                    L.append('noncomputable def leaf_%d : UREC.LeafWZ 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) :=' % loc)
                    L.append('  UREC.LeafWZ.ofLeafW (UREC.LeafW.ofLeafX (UREC.C5Key.LeafX.ofPinPow (k := 5) (by norm_num) (K := %s) (fun delta => %s_okLU (delta := delta) (mu0 := 0)) rfl (fun _ _ => rfl) '
                             'hmF_%d %d CSc HSc ez_%d (fun P => InBox 96 CSc HSc P) (fun _ _ h => h) '
                             '(fun C H => NECK1H.Cell.boxInB C H CSc HSc) (fun _ _ h _ _ hP => NECK1H.Cell.inBox_mono h hP)' % (kd_nm, kd_nm, loc, recs[n]['cls'], loc))
                    L.append('    (fun P hR hLf => UREC.C5Sem.hTex_%s rfl (by decide) rfl rfl hG2_%d rfl rfl hmF_%d hD_%d P hR.2.1.le (UREC.C5Key.inBox_gPins_of_boxPinInB (by omega) hpinLeaf_%d hR.2.1.le hLf))' % (ch, loc, loc, loc, loc))
                    L.append('    hTin_%d' % loc)
                    L.append('    (fun P hR _ u2 u3 X hz => by have hgPos : 0 < gPins 5 P 0 := (by rw [gPins_0]; exact kthRoot_pos hR.2.1); rw [← UREC.C5Key.PeC5r_gPins hR.2.1.le] at hz; exact %s (gPins 5 P) hgPos u2 u3 X hz)' % tcall)
                    L.append('    (fun P hR _ z hz => by have hgPos : 0 < gPins 5 P 0 := (by rw [gPins_0]; exact kthRoot_pos hR.2.1); rw [← UREC.C5Key.PeC5r_gPins hR.2.1.le]; exact %s (gPins 5 P) hgPos z hz)' % kcall)
                    L.append('    (fun P hR _ z hz => by have hgPos : 0 < gPins 5 P 0 := (by rw [gPins_0]; exact kthRoot_pos hR.2.1); rw [← UREC.C5Key.PeC5r_gPins hR.2.1.le]; exact %s (gPins 5 P) hgPos z hz)' % dcall)
                    L.append('    henc_%d) hUuniq)' % loc)
                elif ch == 'E' and l.get('edivs'):

                    ge_ = 'NECK1B.Crn.GlueEDIVSV1'
                    (p0, a0), (p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, a5) = geK(0), geK(1), geK(2), geK(3), geK(4), geK(5)
                    (p9, a9) = geK(9)
                    kcall = 'fun P hR _ z hz hz0 => %s.hkill_EDIVS %s %s %s %s %s %s %s %s %s %s %s %s %s P hR.2.1 hR.2.2 z hz hz0' % (
                        ge_, sideK, p0, p1, p2, p3, p4, p5, a0, a1, a2, a3, a4, a5)
                    dcall = '%s.hdom_EDIVS %s %s %s %s %s %s %s' % (ge_, sideK, p2, p3, p9, a2, a3, a9)
                    tcall = '%s.hTnz_EDIVS %s %s %s %s %s' % (ge_, sideK, p4, p5, a4, a5)
                    L.append('noncomputable def leaf_%d : UREC.LeafWZ 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) :=' % loc)
                    L.append('  UREC.LeafWZ.ofZkD ⟨%d, CSc, HSc, ez_%d⟩ (fun P => InBox 96 CSc HSc P) (fun _ _ h => h) '
                             '(fun C H => NECK1H.Cell.boxInB C H CSc HSc) (fun _ _ h _ _ hP => NECK1H.Cell.inBox_mono h hP) '
                             'lnEKind (fun delta => lnEKind_okLU (delta := delta) (mu0 := 0)) '
                             '(NECK1H.GlueOP.memTL %s %s.CS %s.HS KU_%d tU_%d KF_%d tF_%d)' % (recs[n]['cls'], loc, LAY, lm, lm, loc, loc, loc, loc))
                    L.append("    (by intro P z z' h hz; obtain ⟨hb, hU, hF⟩ := hz; exact ⟨hb, by rw [← h 0 (by decide), ← h 1 (by decide)]; exact hU, by have heq : (List.range KF_%d.m).map (fun j => z (j + 2)) = (List.range KF_%d.m).map (fun j => z' (j + 2)) := List.map_congr_left (fun j hj => h (j + 2) (by rw [List.mem_range] at hj; rw [hmF_%d] at hj; change j + 2 < 8; omega)); rw [← heq]; exact hF⟩)" % (loc, loc, loc))
                    L.append('    UREC.CrnSem.zero_congr_E')
                    L.append('    (fun P _ hLf => UREC.CrnSem.hTex_E rfl (by decide) rfl rfl hG2_%d rfl rfl hmF_%d hD_%d P (NECK1H.Cell.inBox_mono contK_%d hLf))' % (loc, loc, loc, loc))
                    L.append('    (fun P hR hLf z hz => hTin_%d P hR hLf z hz)' % loc)
                    L.append('    (fun P hR _ u2 u3 X hz => %s P hR.2.1 u2 u3 X hz)' % tcall)
                    L.append('    (%s)' % kcall)
                    L.append('    (fun P hR _ z hz _ => %s P hR.2.1 z hz)' % dcall)
                    L.append('    henc_%d hUuniq' % loc)
                elif ch == 'E':
                    (p5, a5), (p6, a6), (p7, a7), (p8, a8), (p9, a9) = geK(5), geK(6), geK(7), geK(8), geK(9)
                    if ('ge', 1) in pos and ('ge', 2) in pos:
                        (p1, a1), (p2, a2) = geK(1), geK(2)
                        kcall = 'fun P hR _ z hz hz0 => LB3W.Crn.GlueEV1.hkill_K1 %s %s %s %s %s %s %s %s %s %s %s %s %s P hR.2.1 z hz hz0' % (
                            sideK, p1, p2, p5, p6, p7, p8, a1, a2, a5, a6, a7, a8)
                    elif ('ge', 3) in pos and ('ge', 4) in pos:
                        (p3, a3), (p4, a4) = geK(3), geK(4)
                        kcall = 'fun P hR _ z hz hz0 => LB3W.Crn.GlueEV1.hkill_K2 %s %s %s %s %s %s %s %s %s %s %s %s %s P hR.2.1 z hz hz0' % (
                            sideK, p3, p4, p5, p6, p7, p8, a3, a4, a5, a6, a7, a8)
                    elif ('imNe', 0) in pos:
                        L.append('theorem a_%d_m0 : KA.imNe (.out 0) ∈ tF_%d.atoms := by rw [at_%d]; decide' % (loc, loc, loc))
                        kcall = 'fun P hR _ z hz _ => LB3W.Crn.GlueEV1.hkill_T2 %s a_%d_m0 P hR.2.1 z hz' % (sideK, loc)
                    else:
                        raise SystemExit('E record %s / %d: no kill route' % (lm, iF))
                    dcall = 'LB3W.Crn.GlueEV1.hdom %s %s %s %s %s %s %s' % (sideK, p5, p6, p9, a5, a6, a9)
                    tcall = 'LB3W.Crn.GlueEV1.hTnz %s %s %s %s %s' % (sideK, p7, p8, a7, a8)
                    L.append('noncomputable def leaf_%d : UREC.LeafWZ 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) :=' % loc)
                    L.append('  UREC.LeafWZ.ofZkD ⟨%d, CSc, HSc, ez_%d⟩ (fun P => InBox 96 CSc HSc P) (fun _ _ h => h) '
                             '(fun C H => NECK1H.Cell.boxInB C H CSc HSc) (fun _ _ h _ _ hP => NECK1H.Cell.inBox_mono h hP) '
                             'lnEKind (fun delta => lnEKind_okLU (delta := delta) (mu0 := 0)) '
                             '(NECK1H.GlueOP.memTL %s %s.CS %s.HS KU_%d tU_%d KF_%d tF_%d)' % (recs[n]['cls'], loc, LAY, lm, lm, loc, loc, loc, loc))
                    L.append("    (by intro P z z' h hz; obtain ⟨hb, hU, hF⟩ := hz; exact ⟨hb, by rw [← h 0 (by decide), ← h 1 (by decide)]; exact hU, by have heq : (List.range KF_%d.m).map (fun j => z (j + 2)) = (List.range KF_%d.m).map (fun j => z' (j + 2)) := List.map_congr_left (fun j hj => h (j + 2) (by rw [List.mem_range] at hj; rw [hmF_%d] at hj; change j + 2 < 8; omega)); rw [← heq]; exact hF⟩)" % (loc, loc, loc))
                    L.append('    UREC.CrnSem.zero_congr_E')
                    L.append('    (fun P _ hLf => UREC.CrnSem.hTex_E rfl (by decide) rfl rfl hG2_%d rfl rfl hmF_%d hD_%d P (NECK1H.Cell.inBox_mono contK_%d hLf))' % (loc, loc, loc, loc))
                    L.append('    (fun P hR hLf z hz => hTin_%d P hR hLf z hz)' % loc)
                    L.append('    (fun P hR _ u2 u3 X hz => %s P hR.2.1 u2 u3 X hz)' % tcall)
                    L.append('    (%s)' % kcall)
                    L.append('    (fun P hR _ z hz _ => %s P hR.2.1 z hz)' % dcall)
                    L.append('    henc_%d hUuniq' % loc)
                elif ch == 'NTep':

                    gs = 'UREC.LNNT.GlueNTep'
                    kindNT = '(K := lnNTepKind) (fun delta => lnNTepKind_okLU (delta := delta) (mu0 := 0))'
                    if is_ntep_h(l):
                        gh = 'KDNT.GlueNTepH'
                        kindNT = '(K := KDNT.lnNTepHKind) (fun delta => KDNT.lnNTepHKind_okLU (delta := delta) (mu0 := 0))'
                        (p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, a5), (p6, a6), (p7, a7) = geK(1), geK(2), geK(3), geK(4), geK(5), geK(6), geK(7)
                        if ('reNegS', 0) in pos:
                            rk_, rl_ = 0, 'hkill_H'
                        elif ('reNegS', 8) in pos:
                            rk_, rl_ = 8, 'hkill_S'
                        else:
                            raise SystemExit('NTepH record %s / %d: no route H / S (%s)' % (lm, iF, l['atoms']))
                        nm_r = 'a_%d_rS%d' % (loc, rk_)
                        L.append('theorem %s : KA.reNegS (.out %d) ∈ tF_%d.atoms := by rw [at_%d]; decide' % (nm_r, rk_, loc, loc))
                        kcall = 'fun P hR _ z hz _ => %s.%s %s %s %s %s %s %s %s %s P hR.2.1 hR.2.2 z hz' % (
                            gh, rl_, sideK, p1, p4, p5, nm_r, a1, a4, a5)
                        dcall = '%s.hdom %s %s %s %s %s %s %s %s %s' % (gh, sideK, p2, p3, p6, p7, a2, a3, a6, a7)
                        tcall = '%s.hTnz %s %s %s %s %s' % (gh, sideK, p4, p5, a4, a5)
                    elif is_ntep_b(l):
                        kk_ = [o_ - 2 for (t_, o_) in pos if t_ == 'ltQ' and 2 <= o_ <= 5]
                        assert len(kk_) == 1 and all(('ltQ', o_) in pos for o_ in (0, 1, 6, 7, 8)), ('SeptAtoms', lm, iF, l['atoms'])
                        kk_ = kk_[0]
                        L.append('theorem hbS_%d : SEPX.Rec.boxS %s.CS %s.HS = true := by decide +kernel' % (loc, lm, lm))
                        L.append('theorem hnzI_%d : 5 ∈ KF_%d.nzI := by decide +kernel' % (loc, loc))
                        L.append('theorem haS_%d : SEPX.Rec.SeptAtoms tF_%d.atoms %d := by' % (loc, loc, kk_))
                        L.append('  rw [at_%d]; exact ⟨%s⟩' % (loc, ', '.join('⟨%d, by decide⟩' % pos[('ltQ', o_)][3] for o_ in (0, 1, 6, 7, 8, 2 + kk_))))
                        sideB = 'rfl rfl rfl hmF_%d hnzI_%d (by decide) hG2_%d hD_%d hbS_%d (by decide) haS_%d' % (loc, loc, loc, loc, loc, loc)
                        kcall = 'fun P hR _ z hz hz0 => SEPX.Rec.hkillz_sept %s hbS_%d (by decide) haS_%d P hR.2.1 hR.2.2 z hz hz0' % (sideK, loc, loc)
                        dcall = 'SEPX.Rec.hdom_sept %s' % sideB
                        tcall = 'SEPX.Rec.hTnz_sept %s' % sideB
                    else:
                     (p4, a4), (p5, a5), (p6, a6), (p7, a7), (p8, a8), (p9, a9) = geK(4), geK(5), geK(6), geK(7), geK(8), geK(9)
                    if is_ntep_h(l) or is_ntep_b(l):
                        pass
                    elif ('ge', 0) in pos and ('ge', 1) in pos:
                        (p0, a0), (p1, a1) = geK(0), geK(1)
                        kcall = 'fun P hR _ z hz hz0 => %s.hkill_K1 %s %s %s %s %s %s %s %s %s %s %s %s %s P hR.2.1 hR.2.2 z hz hz0' % (
                            gs, sideK, p0, p1, p4, p5, p6, p7, a0, a1, a4, a5, a6, a7)
                    elif ('ge', 2) in pos and ('ge', 3) in pos:
                        (p2, a2), (p3, a3) = geK(2), geK(3)
                        kcall = 'fun P hR _ z hz hz0 => %s.hkill_K2 %s %s %s %s %s %s %s %s %s %s %s %s %s P hR.2.1 hR.2.2 z hz hz0' % (
                            gs, sideK, p2, p3, p4, p5, p6, p7, a2, a3, a4, a5, a6, a7)
                    else:
                        raise SystemExit('NTep record %s / %d: no kill route (%s)' % (lm, iF, l['atoms']))
                    if not is_ntep_h(l) and not is_ntep_b(l):
                        dcall = '%s.hdom %s %s %s %s %s %s %s %s %s' % (gs, sideK, p4, p5, p8, p9, a4, a5, a8, a9)
                        tcall = '%s.hTnz %s %s %s %s %s' % (gs, sideK, p6, p7, a6, a7)
                    if l.get('tile'):
                        L.append('noncomputable def leaf_%d : UREC.LeafWZ 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) :=' % loc)
                        L.append('  UREC.LNNT.LeafNT.LeafWZ.ofNTZk ' + kindNT + ' rfl '
                                 '(fun _ _ => rfl) UREC.LNNT.AdaptNTep.zero_congr_NTep hmF_%d %d CSc HSc [] (fun P => InBox 96 %s.CS %s.HS (UREC.PinNT.ntPins P)) '
                                 '(fun P hR h => hLN_%d P hR h) (fun _ _ => false) (fun _ _ h => absurd h (by simp))' % (loc, recs[n]['cls'], lm, lm, loc))
                        L.append('    (fun P hR hLf => UREC.LNNT.AdaptNTep.hTex_NTep rfl (by decide) rfl rfl hG2_%d rfl rfl hmF_%d hD_%d P hR.2.1 hR.2.2 hLf)' % (loc, loc, loc))
                        L.append('    (fun P hR hLf z hz => hTin_%d P hR (hLN_%d P hR hLf) z hz)' % (loc, loc))
                        L.append('    (fun P hR _ u2 u3 X hz => %s P hR.2.1 hR.2.2 u2 u3 X hz)' % tcall)
                        L.append('    (%s)' % kcall)
                        L.append('    (fun P hR _ z hz _ => %s P hR.2.1 hR.2.2 z hz)' % dcall)
                        L.append('    (fun P hR hLf => henc_%d P hR (hLN_%d P hR hLf)) hUuniq' % (loc, loc))
                    else:
                        L.append('noncomputable def leaf_%d : UREC.LeafWZ 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) :=' % loc)
                        L.append('  UREC.LNNT.LeafNT.LeafWZ.ofNTZk ' + kindNT + ' rfl '
                                 '(fun _ _ => rfl) UREC.LNNT.AdaptNTep.zero_congr_NTep hmF_%d %d CSc HSc [] (fun P => InBox 96 CSc HSc P) (fun _ _ h => h) '
                                 '(fun C H => NECK1H.Cell.boxInB C H CSc HSc) (fun _ _ h _ _ hP => NECK1H.Cell.inBox_mono h hP)' % (loc, recs[n]['cls']))
                        L.append('    (fun P hR hLf => UREC.LNNT.AdaptNTep.hTex_NTep rfl (by decide) rfl rfl hG2_%d rfl rfl hmF_%d hD_%d P hR.2.1 hR.2.2 '
                                 '(UREC.PinNT.inBox_ntPins_of_boxNTInB hpinLeaf_%d hR.2.1 hR.2.2 hLf))' % (loc, loc, loc, loc))
                        L.append('    hTin_%d' % loc)
                        L.append('    (fun P hR _ u2 u3 X hz => %s P hR.2.1 hR.2.2 u2 u3 X hz)' % tcall)
                        L.append('    (%s)' % kcall)
                        L.append('    (fun P hR _ z hz _ => %s P hR.2.1 hR.2.2 z hz)' % dcall)
                        L.append('    henc_%d hUuniq' % loc)
                elif ch == 'C5Lp':

                    assert l.get('tile'), ('C5Lp records are tiles', lm)
                    gc = 'UREC.LNC5L.GlueC5L'
                    (p4, a4), (p5, a5), (p6, a6), (p7, a7), (p8, a8), (p9, a9) = geK(4), geK(5), geK(6), geK(7), geK(8), geK(9)
                    if ('ge', 0) in pos and ('ge', 1) in pos:
                        (p0, a0), (p1, a1) = geK(0), geK(1)
                        kcall = 'fun P hR _ z hz _ => %s.hkill_K1 %s %s %s %s %s %s %s %s %s %s %s %s %s P hR.2.1 hR.2.2 z hz' % (
                            gc, sideK, p0, p1, p4, p5, p6, p7, a0, a1, a4, a5, a6, a7)
                    elif ('ge', 2) in pos and ('ge', 3) in pos:
                        (p2, a2), (p3, a3) = geK(2), geK(3)
                        kcall = 'fun P hR _ z hz _ => %s.hkill_K2 %s %s %s %s %s %s %s %s %s %s %s %s %s P hR.2.1 hR.2.2 z hz' % (
                            gc, sideK, p2, p3, p4, p5, p6, p7, a2, a3, a4, a5, a6, a7)
                    else:
                        raise SystemExit('C5Lp record %s / %d: no kill route (%s)' % (lm, iF, l['atoms']))
                    dcall = '%s.hdom %s %s %s %s %s %s %s %s %s' % (gc, sideK, p4, p5, p8, p9, a4, a5, a8, a9)
                    tcall = '%s.hTnz %s %s %s %s %s' % (gc, sideK, p6, p7, a6, a7)
                    L.append('noncomputable def leaf_%d : UREC.LeafWZ 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) :=' % loc)
                    L.append('  UREC.LNC5L.LeafC5L.LeafWZ.ofC5LZk (K := UREC.LNC5L.lnC5LpKind) (fun delta => UREC.LNC5L.lnC5LpKind_okLU (delta := delta) (mu0 := 0)) rfl '
                             '(fun _ _ => rfl) UREC.LNC5L.zero_congr_C5L hmF_%d %d CSc HSc [] (fun P => InBox 96 %s.CS %s.HS (UREC.PinC5L.c5lPins P)) '
                             '(fun P hR h => hLN_%d P hR h) (fun _ _ => false) (fun _ _ h => absurd h (by simp))' % (loc, recs[n]['cls'], lm, lm, loc))
                    L.append('    (fun P hR hLf => UREC.LNC5L.AdaptC5L.hTex_C5L rfl (by decide) rfl rfl hG2_%d rfl rfl hmF_%d hD_%d P hR.2.1 hR.2.2 hLf)' % (loc, loc, loc))
                    L.append('    (fun P hR hLf z hz => hTin_%d P hR (hLN_%d P hR hLf) z hz)' % (loc, loc))
                    L.append('    (fun P hR _ u2 u3 X hz => %s P hR.2.1 hR.2.2 u2 u3 X hz)' % tcall)
                    L.append('    (%s)' % kcall)
                    L.append('    (fun P hR _ z hz _ => %s P hR.2.1 hR.2.2 z hz)' % dcall)
                    L.append('    (fun P hR hLf => henc_%d P hR (hLN_%d P hR hLf)) hUuniq' % (loc, loc))
                elif ch == 'Z4trp':

                    gz = 'UREC.LNZ4.GlueZ4tp'
                    (p4, a4), (p5, a5), (p6, a6), (p7, a7), (p8, a8), (p9, a9) = geK(4), geK(5), geK(6), geK(7), geK(8), geK(9)
                    if ('ge', 0) in pos and ('ge', 1) in pos:
                        (p0, a0), (p1, a1) = geK(0), geK(1)
                        kcall = 'fun P hR _ z hz hz0 => %s.hkill_K1 %s %s %s %s %s %s %s %s %s %s %s %s %s P hR.2.1 hR.2.2 z hz hz0' % (
                            gz, sideK, p0, p1, p4, p5, p6, p7, a0, a1, a4, a5, a6, a7)
                    elif ('ge', 2) in pos and ('ge', 3) in pos:
                        (p2, a2), (p3, a3) = geK(2), geK(3)
                        kcall = 'fun P hR _ z hz hz0 => %s.hkill_K2 %s %s %s %s %s %s %s %s %s %s %s %s %s P hR.2.1 hR.2.2 z hz hz0' % (
                            gz, sideK, p2, p3, p4, p5, p6, p7, a2, a3, a4, a5, a6, a7)
                    else:
                        raise SystemExit('Z4trp record %s / %d: no kill route (%s)' % (lm, iF, l['atoms']))
                    dcall = '%s.hdom %s %s %s %s %s %s %s %s %s' % (gz, sideK, p4, p5, p8, p9, a4, a5, a8, a9)
                    tcall = '%s.hTnz %s %s %s %s %s' % (gz, sideK, p6, p7, a6, a7)
                    L.append('noncomputable def leaf_%d : UREC.LeafWZ 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) :=' % loc)
                    if l.get('tile'):
                        L.append('  UREC.LNZ4.LeafZ4.LeafWZ.ofTRZk (K := lnZ4tpKind) (fun delta => lnZ4tpKind_okLU (delta := delta) (mu0 := 0)) rfl '
                                 '(fun _ _ => rfl) UREC.LNZ4.AdaptZ4tp.zero_congr_Z4tp hmF_%d %d CSc HSc [] (fun P => InBox 96 %s.CS %s.HS (UREC.PinTR.trPins P)) '
                                 '(fun P hR h => hLN_%d P hR h) (fun _ _ => false) (fun _ _ h => absurd h (by simp))' % (loc, recs[n]['cls'], lm, lm, loc))
                        L.append('    (fun P hR hLf => UREC.LNZ4.AdaptZ4tp.hTex_Z4tp rfl (by decide) rfl rfl hG2_%d rfl rfl hmF_%d hD_%d P hR.2.1 hR.2.2 hLf)' % (loc, loc, loc))
                        L.append('    (fun P hR hLf z hz => hTin_%d P hR (hLN_%d P hR hLf) z hz)' % (loc, loc))
                        L.append('    (fun P hR _ u2 u3 X hz => %s P hR.2.1 hR.2.2 u2 u3 X hz)' % tcall)
                        L.append('    (%s)' % kcall)
                        L.append('    (fun P hR _ z hz _ => %s P hR.2.1 hR.2.2 z hz)' % dcall)
                        L.append('    (fun P hR hLf => henc_%d P hR (hLN_%d P hR hLf)) hUuniq' % (loc, loc))
                    else:
                        L.append('  UREC.LNZ4.LeafZ4.LeafWZ.ofTRZk (K := lnZ4tpKind) (fun delta => lnZ4tpKind_okLU (delta := delta) (mu0 := 0)) rfl '
                                 '(fun _ _ => rfl) UREC.LNZ4.AdaptZ4tp.zero_congr_Z4tp hmF_%d %d CSc HSc [] (fun P => InBox 96 CSc HSc P) (fun _ _ h => h) '
                                 '(fun C H => NECK1H.Cell.boxInB C H CSc HSc) (fun _ _ h _ _ hP => NECK1H.Cell.inBox_mono h hP)' % (loc, recs[n]['cls']))
                        L.append('    (fun P hR hLf => UREC.LNZ4.AdaptZ4tp.hTex_Z4tp rfl (by decide) rfl rfl hG2_%d rfl rfl hmF_%d hD_%d P hR.2.1 hR.2.2 '
                                 '(UREC.PinTR.inBox_trPins_of_boxTRInB hpinLeaf_%d hR.2.1 hR.2.2 hLf))' % (loc, loc, loc, loc))
                        L.append('    hTin_%d' % loc)
                        L.append('    (fun P hR _ u2 u3 X hz => %s P hR.2.1 hR.2.2 u2 u3 X hz)' % tcall)
                        L.append('    (%s)' % kcall)
                        L.append('    (fun P hR _ z hz _ => %s P hR.2.1 hR.2.2 z hz)' % dcall)
                        L.append('    henc_%d hUuniq' % loc)
                elif ch == 'NSep':

                    gs = 'UREC.LNNS.GlueNSep'
                    gd = 'UREC.LNNS.GlueNSepDom'
                    (p4, a4), (p5, a5), (p6, a6), (p7, a7), (p8, a8), (p9, a9) = geK(4), geK(5), geK(6), geK(7), geK(8), geK(9)
                    if ('ge', 0) in pos and ('ge', 1) in pos:
                        (p0, a0), (p1, a1) = geK(0), geK(1)
                        kcall = 'fun P hR _ z hz _ => %s.hkill_K1 %s %s %s %s %s %s %s %s %s %s %s %s %s P hR.2.1 hR.2.2 z hz' % (
                            gs, sideK, p0, p1, p4, p5, p6, p7, a0, a1, a4, a5, a6, a7)
                    elif ('ge', 2) in pos and ('ge', 3) in pos:
                        (p2, a2), (p3, a3) = geK(2), geK(3)
                        kcall = 'fun P hR _ z hz _ => %s.hkill_K2 %s %s %s %s %s %s %s %s %s %s %s %s %s P hR.2.1 hR.2.2 z hz' % (
                            gs, sideK, p2, p3, p4, p5, p6, p7, a2, a3, a4, a5, a6, a7)
                    else:
                        raise SystemExit('NSep record %s / %d: no kill route (%s)' % (lm, iF, l['atoms']))
                    dcall = '%s.hdom %s %s %s %s %s %s %s %s %s' % (gd, sideK, p4, p5, p8, p9, a4, a5, a8, a9)
                    tcall = '%s.hTnz %s %s %s %s %s' % (gd, sideK, p6, p7, a6, a7)
                    hdr = ('  UREC.LNNS.LeafNS.LeafWZ.ofPinPowNTZk (k := 3) (by norm_num) (K := lnNSepKind) '
                           '(fun delta => lnNSepKind_okLU (delta := delta) (mu0 := 0)) rfl (fun _ _ => rfl) UREC.LNNS.AdaptNSep.zero_congr_NSep '
                           'hmF_%d %d CSc HSc [] ' % (loc, recs[n]['cls']))
                    L.append('noncomputable def leaf_%d : UREC.LeafWZ 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) :=' % loc)
                    if l.get('tile'):
                        L.append(hdr + '(fun P => InBox 96 %s.CS %s.HS (UREC.PinNT.ntPins P)) (fun P hR h => hLN_%d P hR h) (fun _ _ => false) '
                                 '(fun _ _ h => absurd h (by simp))' % (lm, lm, loc))
                        L.append('    (fun P hR hLf => UREC.LNNS.AdaptNSep.hTex_NSep rfl (by decide) rfl rfl hG2_%d rfl rfl hmF_%d hD_%d P hR.2.1 hR.2.2 hLf)' % (
                            loc, loc, loc))
                        L.append('    (fun P hR hLf z hz => hTin_%d P hR (hLN_%d P hR hLf) z hz)' % (loc, loc))
                        L.append('    (fun P hR _ u2 u3 X hz => %s P hR.2.1 hR.2.2 u2 u3 X hz)' % tcall)
                        L.append('    (%s)' % kcall)
                        L.append('    (fun P hR _ z hz _ => %s P hR.2.1 hR.2.2 z hz)' % dcall)
                        L.append('    (fun P hR hLf => henc_%d P hR (hLN_%d P hR hLf)) hUuniq' % (loc, loc))
                    else:
                        L.append(hdr + '(fun P => InBox 96 CSc HSc P) (fun _ _ h => h) (fun C H => NECK1H.Cell.boxInB C H CSc HSc) '
                                 '(fun _ _ h _ _ hP => NECK1H.Cell.inBox_mono h hP)')
                        L.append('    (fun P hR hLf => UREC.LNNS.AdaptNSep.hTex_NSep rfl (by decide) rfl rfl hG2_%d rfl rfl hmF_%d hD_%d P hR.2.1 hR.2.2 '
                                 '(UREC.PinNT.inBox_ntPins_of_boxNTInB hpinLeaf_%d hR.2.1 hR.2.2 hLf))' % (loc, loc, loc, loc))
                        L.append('    hTin_%d' % loc)
                        L.append('    (fun P hR _ u2 u3 X hz => %s P hR.2.1 hR.2.2 u2 u3 X hz)' % tcall)
                        L.append('    (%s)' % kcall)
                        L.append('    (fun P hR _ z hz _ => %s P hR.2.1 hR.2.2 z hz)' % dcall)
                        L.append('    henc_%d hUuniq' % loc)
                elif ch == 'Ses':

                    gs = 'UREC.LNSes.GlueSes'
                    (p4, a4), (p5, a5), (p6, a6), (p7, a7), (p8, a8) = geK(4), geK(5), geK(6), geK(7), geK(8)
                    if ('ge', 0) in pos and ('ge', 1) in pos:
                        (p0, a0), (p1, a1) = geK(0), geK(1)
                        kcall = 'fun P hR _ z hz hz0 => %s.hkill_K1 %s %s %s %s %s %s %s %s %s %s %s %s %s P hR.2.1 hR.2.2 z hz hz0' % (
                            gs, sideK, p0, p1, p4, p5, p6, p7, a0, a1, a4, a5, a6, a7)
                    elif ('ge', 2) in pos and ('ge', 3) in pos:
                        (p2, a2), (p3, a3) = geK(2), geK(3)
                        kcall = 'fun P hR _ z hz hz0 => %s.hkill_K2 %s %s %s %s %s %s %s %s %s %s %s %s %s P hR.2.1 hR.2.2 z hz hz0' % (
                            gs, sideK, p2, p3, p4, p5, p6, p7, a2, a3, a4, a5, a6, a7)
                    else:
                        raise SystemExit('Ses record %s / %d: no kill route (%s)' % (lm, iF, l['atoms']))
                    dcall = '%s.hdom %s %s %s %s %s %s %s' % (gs, sideK, p4, p5, p8, a4, a5, a8)
                    tcall = '%s.hTnz %s %s %s %s %s' % (gs, sideK, p6, p7, a6, a7)
                    L.append('noncomputable def leaf_%d : UREC.LeafWZ 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) :=' % loc)
                    L.append('  UREC.LeafWZ.ofZkD ⟨%d, CSc, HSc, []⟩ (fun P => InBox 96 CSc HSc P) (fun _ _ h => h) '
                             '(fun C H => NECK1H.Cell.boxInB C H CSc HSc) (fun _ _ h _ _ hP => NECK1H.Cell.inBox_mono h hP) '
                             'lnSesKind (fun delta => lnSesKind_okLU (delta := delta) (mu0 := 0)) '
                             '(NECK1H.GlueOP.memTL %s %s.CS %s.HS KU_%d tU_%d KF_%d tF_%d)' % (recs[n]['cls'], LAY, lm, lm, loc, loc, loc, loc))
                    L.append("    (by intro P z z' h hz; obtain ⟨hb, hU, hF⟩ := hz; exact ⟨hb, by rw [← h 0 (by decide), ← h 1 (by decide)]; exact hU, by have heq : (List.range KF_%d.m).map (fun j => z (j + 2)) = (List.range KF_%d.m).map (fun j => z' (j + 2)) := List.map_congr_left (fun j hj => h (j + 2) (by rw [List.mem_range] at hj; rw [hmF_%d] at hj; change j + 2 < 8; omega)); rw [← heq]; exact hF⟩)" % (loc, loc, loc))
                    L.append('    UREC.LNSes.AdaptSes.zero_congr_Ses')
                    L.append('    (fun P _ hLf => UREC.LNSes.AdaptSes.hTex_Ses rfl (by decide) '
                             '((show KU_%d.FP = NTCHART1.KindsSEV1.FP_U_LN from rfl).trans UREC.LNSes.AdaptSes.FPU_eq) '
                             '((show KU_%d.FO = NTCHART1.KindsSEV1.FO_U_LN from rfl).trans UREC.LNSes.AdaptSes.FOU_eq) '
                             'hG2_%d rfl rfl hmF_%d hD_%d P (NECK1H.Cell.inBox_mono contK_%d hLf))' % (loc, loc, loc, loc, loc, loc))
                    L.append('    (fun P hR hLf z hz => hTin_%d P hR hLf z hz)' % loc)
                    L.append('    (fun P hR _ u2 u3 X hz => %s P hR.2.1 u2 u3 X hz)' % tcall)
                    L.append('    (%s)' % kcall)
                    L.append('    (fun P hR _ z hz _ => %s P hR.2.1 z hz)' % dcall)
                    L.append('    henc_%d hUuniq' % loc)
                elif ch == 'H1':
                    (p5, a5), (p6, a6), (p7, a7), (p8, a8), (p9, a9) = geK(5), geK(6), geK(7), geK(8), geK(9)
                    if ('ge', 1) in pos and ('ge', 2) in pos:
                        (p1, a1), (p2, a2) = geK(1), geK(2)
                        kcall = 'LB3W.Crn.GlueH1V1.hkill_K1 %s %s %s %s %s' % (sideK, p1, p2, a1, a2)
                    elif ('ge', 3) in pos and ('ge', 4) in pos:
                        (p3, a3), (p4, a4) = geK(3), geK(4)
                        kcall = 'LB3W.Crn.GlueH1V1.hkill_K2 %s %s %s %s %s' % (sideK, p3, p4, a3, a4)
                    elif ('imNe', 0) in pos:
                        L.append('theorem a_%d_m0 : KA.imNe (.out 0) ∈ tF_%d.atoms := by rw [at_%d]; decide' % (loc, loc, loc))
                        kcall = 'LB3W.Crn.GlueH1V1.hkill_T2 %s a_%d_m0' % (sideK, loc)
                    else:
                        raise SystemExit('H1 record %s / %d: no kill route' % (lm, iF))
                    dcall = 'LB3W.Crn.GlueH1V1.hdom %s %s %s %s %s %s %s' % (sideK, p5, p6, p9, a5, a6, a9)
                    tcall = 'LB3W.Crn.GlueH1V1.hTnz %s %s %s %s %s' % (sideK, p7, p8, a7, a8)
                    L.append('noncomputable def leaf_%d : UREC.LeafWZ 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) :=' % loc)
                    L.append('  UREC.LeafWZ.ofZkD ⟨%d, CSc, HSc, ez_%d⟩ (fun P => InBox 96 CSc HSc P) (fun _ _ h => h) '
                             '(fun C H => NECK1H.Cell.boxInB C H CSc HSc) (fun _ _ h _ _ hP => NECK1H.Cell.inBox_mono h hP) '
                             'lnH1Kind (fun delta => lnH1Kind_okLU (delta := delta) (mu0 := 0)) '
                             '(NECK1H.GlueOP.memTL %s %s.CS %s.HS KU_%d tU_%d KF_%d tF_%d)' % (recs[n]['cls'], loc, LAY, lm, lm, loc, loc, loc, loc))
                    L.append("    (by intro P z z' h hz; obtain ⟨hb, hU, hF⟩ := hz; exact ⟨hb, by rw [← h 0 (by decide), ← h 1 (by decide)]; exact hU, by have heq : (List.range KF_%d.m).map (fun j => z (j + 2)) = (List.range KF_%d.m).map (fun j => z' (j + 2)) := List.map_congr_left (fun j hj => h (j + 2) (by rw [List.mem_range] at hj; rw [hmF_%d] at hj; change j + 2 < 8; omega)); rw [← heq]; exact hF⟩)" % (loc, loc, loc))
                    L.append('    UREC.CrnSem.zero_congr_H1')
                    L.append('    (fun P _ hLf => UREC.CrnSem.hTex_H1 rfl (by decide) rfl rfl hG2_%d rfl rfl hmF_%d hD_%d P (NECK1H.Cell.inBox_mono contK_%d hLf))' % (loc, loc, loc, loc))
                    L.append('    (fun P hR hLf z hz => hTin_%d P hR hLf z hz)' % loc)
                    L.append('    (fun P hR _ u2 u3 X hz => %s P hR.2.1 u2 u3 X hz)' % tcall)
                    L.append('    (fun P hR _ z hz _ => %s P hR.2.1 z hz)' % kcall)
                    L.append('    (fun P hR _ z hz _ => %s P hR.2.1 z hz)' % dcall)
                    L.append('    henc_%d hUuniq' % loc)
                elif ch == 'HXG':
                    (p0, a0), (p1, a1), (p2, a2), (p3, a3), (p4, a4) = geK(0), geK(1), geK(2), geK(3), geK(4)
                    L.append('noncomputable def leaf_%d : UREC.LeafWZ 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) :=' % loc)
                    L.append('  UREC.HXGKey.LeafWZ.ofHXG (ly := %s) (CS := %s.CS) (HS := %s.HS) (KU := KU_%d) (tU := tU_%d) (KF := KF_%d) (tF := tF_%d)' % (
                        LAY, lm, lm, loc, loc, loc, loc))
                    L.append('    hL rfl (by decide +kernel) %s.box_ok eFPU eFOU hG2_%d eFPF eFOF rfl rfl hmF_%d hD_%d' % (lm, loc, loc, loc))
                    L.append('    %s %s %s %s %s %s %s %s %s %s' % (p0, p1, p2, p3, p4, a0, a1, a2, a3, a4))
                    L.append('    rd_%d rfl hrd_%d hsep_%d %d CSc HSc ez_%d (ivOf CSc HSc) hi_%d' % (loc, loc, loc, recs[n]['cls'], loc, loc))
                    L.append('    (fun P => InBox 96 CSc HSc P) (fun _ _ h => h)')
                    L.append('    (fun P hR hLf => ⟨NECK1H.Cell.inBox_mono contK_%d hLf, hR.2.1, hR.2.2⟩)' % loc)
                    L.append('    (fun P hR hLf => ivMem_of_cellBase (by decide) ⟨hLf, hR.2.1, hR.2.2⟩)')
                    L.append('    (fun C H => NECK1H.Cell.boxInB C H CSc HSc) (fun _ _ h _ _ hP => NECK1H.Cell.inBox_mono h hP)')
                    L.append('    hTin_%d hUuniq' % loc)

                if n in blockF:
                    T_, Fall_ = blockF[n]
                    pin_q = '(gPins %d P)' % pp if pp > 1 else 'P'
                    L.append('noncomputable abbrev hFU_%d : List (ℤ × ℤ × ℕ) := [%s]' % (loc, ', '.join('(%d, %d, %d)' % x for x in Fall_)))
                    L.append('theorem hFbU_%d : UREC.PairKey.hullB %s tF_%d hFU_%d = true := by decide +kernel' % (loc, LAY, loc, loc))
                    L.append('noncomputable def ezb_%d : List (Option DZ) := [%s]' % (loc, ', '.join(G5.zlit(Z) for Z in ezb[n])))
                    L.append('theorem hib_%d : NECK1.CellGlue4.inclAll (UREC.KeyU.blockEncU 96 %d hFU_%d) ezb_%d = true := by decide +kernel' % (loc, T_, loc, loc))
                    L.append('theorem hb_%d : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox 96 CSc HSc P → ∀ (u2 u3 : ℂ) (X : D3Sol), '
                             '(leaf_%d).memL P ((leaf_%d).zOf P u2 u3 X) → ∀ m, encMemZ (ezb_%d.getD m none) (UREC.KeyU.kapU (47 + m) P u2 u3 X) :=' % (loc, loc, loc, loc))
                    L.append('  fun P _ _ u2 u3 X hz => UREC.KeyU.blockEncZ hib_%d (UREC.KeyU.blockEncU_mem hL %s.box_ok hFU_%d '
                             '(by show hFU_%d.length ≤ KF_%d.m; rw [hmF_%d]; decide) hFbU_%d %d (Q := %s) hz)' % (loc, lm, loc, loc, loc, loc, loc, T_, pin_q))
                    L.append('noncomputable def lfk_%d : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyU.kapU :=' % loc)
                    L.append('  UREC.KeyU.LeafWZK.ofLeafWZU leaf_%d ezb_%d hb_%d' % (loc, loc, loc))
                else:
                    L.append('noncomputable def lfk_%d : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyU.kapU :=' % loc)
                    L.append('  UREC.KeyU.LeafWZK.ofLeafWZ0 leaf_%d' % loc)

                if DEGKEY:
                    L.append('noncomputable def lfd_%d : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDeg.kapD :=' % loc)
                    if not ezd[n]:
                        L.append('  UREC.KeyDeg.LeafWZK.ofKU lfk_%d [] (fun _ _ _ _ _ _ _ j => by rw [List.getD_eq_default _ _ (by simp)]; trivial)' % loc)
                    else:
                        L.pop()
                        ua, uc, ur = degArgs[n][1]
                        L.append('noncomputable def ezd_%d : List (Option DZ) := [%s]' % (loc, ', '.join(G5.zlit(Z) for Z in ezd[n])))
                        ivE = '(ivOf CSc HSc)'
                        ivG = '(ivOf CE1_%d HE1_%d)' % (loc, loc)
                        cellE = '(ivMem_of_cellBase (by decide) ⟨hLf, hR.2.1, hR.2.2⟩)'
                        cellG = ('(ivMem_of_cellBase (by decide) ⟨UREC.C5Key.inBox_gPins_of_boxPinInB (by omega) hpinE1_%d hR.2.1.le hLf, hgPos, '
                                 'hR.2.2⟩)' % loc)
                        if ch == 'HXG':
                            encT = ('UREC.KeyDeg.degHX %s (NECK1.CellGlue3.rdF %s.SC rd_%d 0) (NECK1.CellGlue3.rdF %s.SC rd_%d 1) '
                                    '(NECK1.CellGlue3.rdF %s.SC rd_%d 3) (NECK1.CellGlue3.rdU %s.SC rd_%d)' % (ivE, LAY, loc, LAY, loc, LAY, loc, LAY, loc))
                            call = ('UREC.KeyDeg.degHX_memTL hL %s.box_ok hD_%d rd_%d hrd_%d hsep_%d (by decide +kernel) %s hz' % (
                                lm, loc, loc, loc, loc, cellE))
                        else:
                            L.append('theorem hUb_%d : baseB %s (tU_%d.cen.getD 0 (0, 0)) (tU_%d.rad.getD 0 0) (%d) (%d) %d = true := by decide +kernel' % (
                                loc, LAY, loc, loc, ua, uc, ur))
                            fd = ' '.join('(UREC.PairKey.fD 96 hF_%d %d)' % (loc, k_) for k_ in (0, 1, 3))
                            ud = '(ofBase 96 (%d) (%d) %d)' % (ua, uc, ur)
                            if ch == 'NSep':
                                fd3 = ' '.join('(UREC.PairKey.fD 96 hF_%d %d)' % (loc, k_) for k_ in (0, 1, 3))
                                encT = 'UREC.LNNS.KeyNSep.degNS %s %s' % (ivE, fd3)
                                call = ('UREC.LNNS.KeyNSep.degNS_memTL hL %s.box_ok hF_%d (by decide) (by show hF_%d.length ≤ KF_%d.m; rw [hmF_%d]; decide) '
                                        'hFb_%d (by decide +kernel) %s hz' % (lm, loc, loc, loc, loc, loc, cellE))
                            if ch == 'Z4trp':
                                fd5 = ' '.join('(UREC.PairKey.fD 96 hF_%d %d)' % (loc, k_) for k_ in (0, 1, 3))
                                encT = 'UREC.LNZ4.KeyZ4tp.degZ4 %s %s %s' % (ivE, fd5, ud)
                                call = ('UREC.LNZ4.KeyZ4tp.degZ4_memTL hL %s.box_ok hF_%d (by decide) (by show hF_%d.length ≤ KF_%d.m; rw [hmF_%d]; decide) '
                                        'hFb_%d (%d, %d, %d) (by rw [hG2_%d]; decide) hUb_%d %s hz hD_%d' % (
                                            lm, loc, loc, loc, loc, loc, ua, uc, ur, loc, loc, cellE, loc))
                            if ch == 'C5Lp':
                                fd5 = ' '.join('(UREC.PairKey.fD 96 hF_%d %d)' % (loc, k_) for k_ in (0, 1, 3))
                                ivC_ = '(ivOf CG1_%d HG1_%d)' % (loc, loc)
                                encT = 'UREC.LNC5L.KeyC5L.degC5L (UREC.LNC5L.KeyC5L.dHC5L %s) (UREC.LNC5L.KeyC5L.dT2C5L %s) %s %s' % (ivC_, ivC_, fd5, ud)
                                cellC_ = c5l_cell(loc, 'hLf')
                                call = ('UREC.LNC5L.KeyC5L.degC5L_memTL hL %s.box_ok hF_%d (by decide) (by show hF_%d.length ≤ KF_%d.m; rw [hmF_%d]; decide) '
                                        'hFb_%d hD_%d (%d, %d, %d) (by rw [hG2_%d]; decide) hUb_%d hR.2.1 hR.2.2 (UREC.LNC5L.KeyC5L.mem_dHC5L hivb_%d %s) '
                                        '(UREC.LNC5L.KeyC5L.mem_dT2C5L hivb_%d %s) hz' % (lm, loc, loc, loc, loc, loc, loc, ua, uc, ur, loc, loc, loc, cellC_, loc, cellC_))
                            if ch == 'NTep':
                                fd5 = ' '.join('(UREC.PairKey.fD 96 hF_%d %d)' % (loc, k_) for k_ in (0, 1, 3))
                                encT = 'UREC.LNNT.KeyNTep.degNT %s %s %s' % (ivE, fd5, ud)
                                call = ('UREC.LNNT.KeyNTep.degNT_memTL hL %s.box_ok hF_%d (by decide) (by show hF_%d.length ≤ KF_%d.m; rw [hmF_%d]; decide) '
                                        'hFb_%d (%d, %d, %d) (by rw [hG2_%d]; decide) hUb_%d (by decide +kernel) %s hz hD_%d' % (
                                            lm, loc, loc, loc, loc, loc, ua, uc, ur, loc, loc, cellE, loc))
                            fn, ivarg, extra = {'E': ('degE', ivE, cellE), 'H1': ('degH1', ivE, '(by decide +kernel) ' + cellE),
                                                'C5hp': ('degC5h', ivG, cellG), 'C5hm': ('degC5h', ivG, cellG),
                                                'C5rp': ('degC5rp', ivG, '(by decide +kernel) ' + cellG),
                                                'C5rm': ('degC5rm', ivG, '(by decide +kernel) ' + cellG),
                                                'Ses': ('degSes', ivE, cellE), 'NTep': ('degNT', ivE, cellE), 'NSep': ('degNS', ivE, cellE), 'Z4trp': ('degZ4', ivE, cellE),
                                                'C5Lp': ('degC5L', ivE, cellE)}[ch]
                            if ch not in ('NTep', 'NSep', 'Z4trp', 'C5Lp'):
                                dns = 'UREC.KeyDegSes' if ch == 'Ses' else 'UREC.KeyDeg'
                                encT = '%s.%s %s %s %s' % (dns, fn, ivarg, fd, ud)
                                lem = {'E': 'degE_memTL', 'H1': 'degH1_memTL', 'C5hp': 'degC5hp_memTL', 'C5hm': 'degC5hm_memTL',
                                       'C5rp': 'degC5rp_memTL', 'C5rm': 'degC5rm_memTL', 'Ses': 'degSes_memTL'}[ch]
                                call = (dns + '.%s hL %s.box_ok hD_%d hF_%d (by decide) (by show hF_%d.length ≤ KF_%d.m; rw [hmF_%d]; decide) '
                                        'hFb_%d (%d, %d, %d) (by rw [hG2_%d]; decide) hUb_%d %s hz' % (
                                            lem, lm, loc, loc, loc, loc, loc, loc, ua, uc, ur, loc, loc, extra))
                        L.append('theorem hid_%d : inclAll (%s) ezd_%d = true := by decide +kernel' % (loc, encT, loc))
                        L.append('theorem hd_%d : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox 96 CSc HSc P → ∀ (u2 u3 : ℂ) (X : D3Sol), '
                                 '(leaf_%d).memL P ((leaf_%d).zOf P u2 u3 X) → ∀ j, encMemZ (ezd_%d.getD j none) (UREC.KeyDeg.degC j u3 X) := by'
                                 % (loc, loc, loc, loc))
                        L.append('  intro P hR hLf u2 u3 X hz')
                        if pp > 1:
                            L.append('  have hgPos : 0 < gPins %d P 0 := by rw [gPins_0]; exact kthRoot_pos hR.2.1' % pp)
                        L.append('  exact UREC.KeyU.blockEncZ hid_%d (%s)' % (loc, call))
                        L.append('noncomputable def lfd_%d : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDeg.kapD :=' % loc)
                        L.append('  UREC.KeyDeg.LeafWZK.ofKU lfk_%d ezd_%d hd_%d' % (loc, loc, loc))

                if SESBLK:
                    if ch == 'NSep' and ezs[n]:
                        gce3, ghe3 = g_box_pow(recs[n]['base'], 3)
                        L.append('noncomputable abbrev CG3_%d : List ℤ := [%s]' % (loc, ', '.join('(%d : ℤ)' % v for v in gce3)))
                        L.append('noncomputable abbrev HG3_%d : List ℕ := [%s]' % (loc, ', '.join('(%d : ℕ)' % v for v in ghe3)))
                        L.append('theorem hpinG3_%d : UREC.C5Key.boxPinInB 96 3 CSc HSc CG3_%d HG3_%d = true := by decide +kernel' % (loc, loc, loc))
                        fd5 = ' '.join('(UREC.PairKey.fD 96 hF_%d %d)' % (loc, k_) for k_ in range(5))
                        L.append('noncomputable def ezs_%d : List (Option DZ) := [%s]' % (loc, ', '.join(G5.zlit(Z) for Z in ezs[n])))
                        L.append('theorem his_%d : inclAll (UREC.LNNS.KeySesNS.sesNSL (ivOf CSc HSc) (ivOf CG3_%d HG3_%d) %s) ezs_%d = true := '
                                 'by decide +kernel' % (loc, loc, loc, fd5, loc))
                        L.append('theorem hs_%d : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox 96 CSc HSc P → ∀ (u2 u3 : ℂ) (X : D3Sol), '
                                 '(leaf_%d).memL P ((leaf_%d).zOf P u2 u3 X) → ∀ j, encMemZ (ezs_%d.getD j none) (UREC.KeyDS.sesB j P u2 u3 X) := by' % (
                                     loc, loc, loc, loc))
                        L.append('  intro P hR hLf u2 u3 X hz')
                        L.append('  have hgPos : 0 < gPins 3 P 0 := by rw [gPins_0]; exact kthRoot_pos hR.2.1')
                        L.append('  exact UREC.KeyU.blockEncZ his_%d (UREC.LNNS.KeySesNS.sesNS_memTL hL %s.box_ok hF_%d (by decide) '
                                 '(by show hF_%d.length ≤ KF_%d.m; rw [hmF_%d]; decide) hFb_%d (by decide +kernel) (by decide +kernel) '
                                 '(ivMem_of_cellBase (by decide) ⟨hLf, hR.2.1, hR.2.2⟩) '
                                 '(ivMem_of_cellBase (by decide) ⟨UREC.C5Key.inBox_gPins_of_boxPinInB (by omega) hpinG3_%d hR.2.1.le hLf, hgPos, hR.2.2⟩) hz)'
                                 % (loc, lm, loc, loc, loc, loc, loc, loc))
                        L.append('noncomputable def lfs_%d : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDS.kapDS :=' % loc)
                        L.append('  UREC.KeyDS.LeafWZK.ofKD lfd_%d ezs_%d hs_%d' % (loc, loc, loc))
                    elif ch == 'Z4trp' and ezs[n]:
                        fd5 = ' '.join('(UREC.PairKey.fD 96 hF_%d %d)' % (loc, k_) for k_ in range(5))
                        L.append('noncomputable def ezs_%d : List (Option DZ) := [%s]' % (loc, ', '.join(G5.zlit(Z) for Z in ezs[n])))
                        L.append('theorem his_%d : inclAll (UREC.LNZ4.KeyZ4tp.sesZ4L (ivOf CSc HSc) %s) ezs_%d = true := by decide +kernel' % (
                            loc, fd5, loc))
                        L.append('theorem hs_%d : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox 96 CSc HSc P → ∀ (u2 u3 : ℂ) (X : D3Sol), '
                                 '(leaf_%d).memL P ((leaf_%d).zOf P u2 u3 X) → ∀ j, encMemZ (ezs_%d.getD j none) (UREC.KeyDS.sesB j P u2 u3 X) := by' % (
                                     loc, loc, loc, loc))
                        L.append('  intro P hR hLf u2 u3 X hz')
                        L.append('  exact UREC.KeyU.blockEncZ his_%d (UREC.LNZ4.KeyZ4tp.sesZ4_memTL hL %s.box_ok hF_%d (by decide) '
                                 '(by show hF_%d.length ≤ KF_%d.m; rw [hmF_%d]; decide) hFb_%d '
                                 '(ivMem_of_cellBase (by decide) ⟨hLf, hR.2.1, hR.2.2⟩) hz)' % (loc, lm, loc, loc, loc, loc, loc))
                        L.append('noncomputable def lfs_%d : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDS.kapDS :=' % loc)
                        L.append('  UREC.KeyDS.LeafWZK.ofKD lfd_%d ezs_%d hs_%d' % (loc, loc, loc))
                    elif ch == 'NTep' and ezs[n]:
                        fd5 = ' '.join('(UREC.PairKey.fD 96 hF_%d %d)' % (loc, k_) for k_ in range(5))
                        L.append('noncomputable def ezs_%d : List (Option DZ) := [%s]' % (loc, ', '.join(G5.zlit(Z) for Z in ezs[n])))
                        L.append('theorem his_%d : inclAll (UREC.LNNT.KeyNTep.sesNTL (ivOf CSc HSc) %s) ezs_%d = true := by decide +kernel' % (
                            loc, fd5, loc))
                        L.append('theorem hs_%d : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox 96 CSc HSc P → ∀ (u2 u3 : ℂ) (X : D3Sol), '
                                 '(leaf_%d).memL P ((leaf_%d).zOf P u2 u3 X) → ∀ j, encMemZ (ezs_%d.getD j none) (UREC.KeyDS.sesB j P u2 u3 X) := by' % (
                                     loc, loc, loc, loc))
                        L.append('  intro P hR hLf u2 u3 X hz')
                        L.append('  exact UREC.KeyU.blockEncZ his_%d (UREC.LNNT.KeyNTep.sesNT_memTL hL %s.box_ok hF_%d (by decide) '
                                 '(by show hF_%d.length ≤ KF_%d.m; rw [hmF_%d]; decide) hFb_%d (by decide +kernel) '
                                 '(ivMem_of_cellBase (by decide) ⟨hLf, hR.2.1, hR.2.2⟩) hz)' % (loc, lm, loc, loc, loc, loc, loc))
                        L.append('noncomputable def lfs_%d : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDS.kapDS :=' % loc)
                        L.append('  UREC.KeyDS.LeafWZK.ofKD lfd_%d ezs_%d hs_%d' % (loc, loc, loc))
                    elif ch == 'Ses' and ezs[n]:
                        L.append('noncomputable def ezs_%d : List (Option DZ) := [%s]' % (loc, ', '.join(G5.zlit(Z) for Z in ezs[n])))
                        L.append('theorem his_%d : inclAll (UREC.KeyDS.sesBlockEnc 96 hF_%d) ezs_%d = true := by decide +kernel' % (loc, loc, loc))
                        L.append('theorem hs_%d : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox 96 CSc HSc P → ∀ (u2 u3 : ℂ) (X : D3Sol), '
                                 '(leaf_%d).memL P ((leaf_%d).zOf P u2 u3 X) → ∀ j, encMemZ (ezs_%d.getD j none) (UREC.KeyDS.sesB j P u2 u3 X) :=' % (
                                     loc, loc, loc, loc))
                        L.append('  fun P _ _ u2 u3 X hz => UREC.KeyU.blockEncZ his_%d (UREC.KeyDS.sesBlockEnc_mem hL %s.box_ok hF_%d '
                                 '(by show hF_%d.length ≤ KF_%d.m; rw [hmF_%d]; decide) hFb_%d hz)' % (loc, lm, loc, loc, loc, loc, loc))
                        L.append('noncomputable def lfs_%d : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDS.kapDS :=' % loc)
                        L.append('  UREC.KeyDS.LeafWZK.ofKD lfd_%d ezs_%d hs_%d' % (loc, loc, loc))
                    else:
                        L.append('noncomputable def lfs_%d : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDS.kapDS :=' % loc)
                        L.append('  UREC.KeyDS.LeafWZK.ofKD lfd_%d [] (fun _ _ _ _ _ _ _ j => by rw [List.getD_eq_default _ _ (by simp)]; trivial)' % loc)

                if DEGX:
                    lemx = {'E': 'degXE_memTL', 'Ses': 'degXSes_memTL', 'C5hp': 'degXC5hp_memTL', 'C5hm': 'degXC5hm_memTL'}.get(ch)
                    if ch == 'C5Lp' and ezx[n]:
                        fdx = ' '.join('(UREC.PairKey.fD 96 hF_%d %d)' % (loc, k_) for k_ in (0, 1, 2, 4))
                        L.append('noncomputable def ezx_%d : List (Option DZ) := [%s]' % (loc, ', '.join(G5.zlit(Z) for Z in ezx[n])))
                        L.append('theorem hix_%d : inclAll (UREC.LNC5L.KeyC5L.degXC5L (UREC.LNC5L.KeyC5L.dHC5L (ivOf CG1_%d HG1_%d)) %s) ezx_%d = true := by decide +kernel' % (
                            loc, loc, loc, fdx, loc))
                        L.append('theorem hx_%d : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox 96 CSc HSc P → ∀ (u2 u3 : ℂ) (X : D3Sol), '
                                 '(leaf_%d).memL P ((leaf_%d).zOf P u2 u3 X) → ∀ j, encMemZ (ezx_%d.getD j none) (UREC.KeyDX.degX j u3 X) := by'
                                 % (loc, loc, loc, loc))
                        L.append('  intro P hR hLf u2 u3 X hz')
                        L.append('  exact UREC.KeyU.blockEncZ hix_%d (UREC.LNC5L.KeyC5L.degXC5L_memTL hL %s.box_ok hF_%d (by decide) '
                                 '(by show hF_%d.length ≤ KF_%d.m; rw [hmF_%d]; decide) hFb_%d hR.2.1 hR.2.2 (UREC.LNC5L.KeyC5L.mem_dHC5L hivb_%d %s) hz)' % (
                                     loc, lm, loc, loc, loc, loc, loc, loc, c5l_cell(loc, 'hLf')))
                        L.append('noncomputable def lfx_%d : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDX.kapDX :=' % loc)
                        L.append('  UREC.KeyDX.LeafWZK.ofKX lfs_%d ezx_%d hx_%d' % (loc, loc, loc))
                    elif ch in ('NTep', 'NSep', 'Z4trp') and ezx[n]:
                        fdx = ' '.join('(UREC.PairKey.fD 96 hF_%d %d)' % (loc, k_) for k_ in (0, 1, 2, 4))
                        L.append('noncomputable def ezx_%d : List (Option DZ) := [%s]' % (loc, ', '.join(G5.zlit(Z) for Z in ezx[n])))
                        L.append('theorem hix_%d : inclAll (UREC.LNNT.KeyNTep.degXNT (ivOf CSc HSc) %s) ezx_%d = true := by decide +kernel' % (
                            loc, fdx, loc))
                        L.append('theorem hx_%d : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox 96 CSc HSc P → ∀ (u2 u3 : ℂ) (X : D3Sol), '
                                 '(leaf_%d).memL P ((leaf_%d).zOf P u2 u3 X) → ∀ j, encMemZ (ezx_%d.getD j none) (UREC.KeyDX.degX j u3 X) := by'
                                 % (loc, loc, loc, loc))
                        L.append('  intro P hR hLf u2 u3 X hz')
                        L.append('  exact UREC.KeyU.blockEncZ hix_%d (UREC.LNNT.KeyNTep.degXNT_memTL hL %s.box_ok hF_%d (by decide) '
                                 '(by show hF_%d.length ≤ KF_%d.m; rw [hmF_%d]; decide) hFb_%d (by decide +kernel) '
                                 '(ivMem_of_cellBase (by decide) ⟨hLf, hR.2.1, hR.2.2⟩) hz)' % (loc, lm, loc, loc, loc, loc, loc))
                        if ch == 'NSep':
                            L[-1] = L[-1].replace('UREC.LNNT.KeyNTep.degXNT_memTL', 'UREC.LNNS.KeyNSep.degXNS_memTL')
                        if ch == 'Z4trp':
                            L[-1] = L[-1].replace('UREC.LNNT.KeyNTep.degXNT_memTL', 'UREC.LNZ4.KeyZ4tp.degXZ4_memTL').replace(
                                'hFb_%d (by decide +kernel) ' % loc, 'hFb_%d ' % loc)
                            L[-4] = L[-4].replace('UREC.LNNT.KeyNTep.degXNT', 'UREC.LNZ4.KeyZ4tp.degXZ4')
                        L.append('noncomputable def lfx_%d : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDX.kapDX :=' % loc)
                        L.append('  UREC.KeyDX.LeafWZK.ofKX lfs_%d ezx_%d hx_%d' % (loc, loc, loc))
                    elif lemx and ezx[n]:
                        L.append('noncomputable def ezx_%d : List (Option DZ) := [%s]' % (loc, ', '.join(G5.zlit(Z) for Z in ezx[n])))
                        tx_ = TIGHTX and ch in ('Ses', 'C5hp', 'C5hm')
                        L.append('theorem hix_%d : inclAll (%s (UREC.PairKey.fD 96 hF_%d 1) (UREC.PairKey.fD 96 hF_%d 2) '
                                 '(UREC.PairKey.fD 96 hF_%d 4)) ezx_%d = true := by decide +kernel' % (loc, 'K1RK.KeyDivT.degXLt' if tx_ else 'UREC.KeyDX.degXL', loc, loc, loc, loc))
                        L.append('theorem hx_%d : ∀ P, NECK1H.Cell.cellBase CSR HSR P → InBox 96 CSc HSc P → ∀ (u2 u3 : ℂ) (X : D3Sol), '
                                 '(leaf_%d).memL P ((leaf_%d).zOf P u2 u3 X) → ∀ j, encMemZ (ezx_%d.getD j none) (UREC.KeyDX.degX j u3 X) := by'
                                 % (loc, loc, loc, loc))
                        L.append('  intro P hR hLf u2 u3 X hz')
                        if pp > 1:
                            gce_, ghe_ = recs[n]['gbase']
                            L.append('  have hgPos : 0 < gPins %d P 0 := by rw [gPins_0]; exact kthRoot_pos hR.2.1' % pp)
                            cellx = ('(ivMem_of_cellBase (by decide) ⟨UREC.C5Key.inBox_gPins_of_boxPinInB (by omega) hpinE1_%d hR.2.1.le hLf, hgPos, '
                                     'hR.2.2⟩)' % loc)
                        else:
                            cellx = '(ivMem_of_cellBase (by decide) ⟨hLf, hR.2.1, hR.2.2⟩)'
                        L.append('  exact UREC.KeyU.blockEncZ hix_%d (%s.%s hL %s.box_ok hF_%d (by decide) '
                                 '(by show hF_%d.length ≤ KF_%d.m; rw [hmF_%d]; decide) hFb_%d %s hz)' % (loc, 'K1RK.KeyDivT' if tx_ else 'UREC.KeyDX', lemx, lm, loc, loc, loc, loc, loc, cellx))
                        L.append('noncomputable def lfx_%d : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDX.kapDX :=' % loc)
                        L.append('  UREC.KeyDX.LeafWZK.ofKX lfs_%d ezx_%d hx_%d' % (loc, loc, loc))
                    else:
                        L.append('noncomputable def lfx_%d : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.KeyDX.kapDX :=' % loc)
                        L.append('  UREC.KeyDX.LeafWZK.ofKX lfs_%d [] (fun _ _ _ _ _ _ _ j => by rw [List.getD_eq_default _ _ (by simp)]; trivial)' % loc)
                if C5KEY:
                    ownz_ = ownz_l[n]
                    if ch == 'C5Lp' and ownz_ is not None:
                        uo_ = degArgs[n][1]
                        L.append('noncomputable def ownZ_%d : Option DZ := %s' % (loc, G5.zlit(ownz_)))
                        L.append('theorem hio_%d : inclO (UREC.LNC5L.KeyC5L.ownC5Enc (UREC.LNC5L.KeyC5L.dHC5L (ivOf CG1_%d HG1_%d)) (UREC.PairKey.fD 96 hF_%d 0) '
                                 '(UREC.PairKey.fD 96 hF_%d 1) (ofBase 96 (%d) (%d) %d)) ownZ_%d = true := by decide +kernel' % (
                                     loc, loc, loc, loc, loc, uo_[0], uo_[1], uo_[2], loc))
                        L.append('noncomputable def lfc_%d : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.LNC5L.KeyC5L.kapDC5 :=' % loc)
                        L.append('  UREC.LNC5L.KeyC5L.LeafWZK.ofKC5 lfx_%d ownZ_%d (fun P hR hLf u2 u3 X hz => encMemZ_of_inclO hio_%d '
                                 '(UREC.LNC5L.KeyC5L.ownC5_memTL hL %s.box_ok hF_%d (by decide) (by show hF_%d.length ≤ KF_%d.m; rw [hmF_%d]; decide) hFb_%d hD_%d '
                                 '(%d, %d, %d) (by rw [hG2_%d]; decide) hUb_%d hR.2.1 hR.2.2 (UREC.LNC5L.KeyC5L.mem_dHC5L hivb_%d %s) hz))' % (
                                     loc, loc, loc, lm, loc, loc, loc, loc, loc, loc, uo_[0], uo_[1], uo_[2], loc, loc, loc,
                                     c5l_cell(loc, '(hLN_%d P hR hLf)' % loc)))
                    else:
                        L.append('noncomputable def lfc_%d : UREC.LeafWZK 96 Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) UREC.LNC5L.KeyC5L.kapDC5 :=' % loc)
                        L.append('  UREC.LNC5L.KeyC5L.LeafWZK.ofKC5_none lfx_%d' % loc)
                if l.get('tile'):
                    L[st_:] = [x_.replace('LeafWZK.ofKU lfk_%d ezd_%d hd_%d' % (loc, loc, loc), 'LeafWZK.ofKU lfk_%d ezd_%d (fun P hR hLf => hd_%d P hR (hLN_%d P hR hLf))' % (loc, loc, loc, loc)).replace('LeafWZK.ofKD lfd_%d ezs_%d hs_%d' % (loc, loc, loc), 'LeafWZK.ofKD lfd_%d ezs_%d (fun P hR hLf => hs_%d P hR (hLN_%d P hR hLf))' % (loc, loc, loc, loc)).replace('LeafWZK.ofKX lfs_%d ezx_%d hx_%d' % (loc, loc, loc), 'LeafWZK.ofKX lfs_%d ezx_%d (fun P hR hLf => hx_%d P hR (hLN_%d P hR hLf))' % (loc, loc, loc, loc)) for x_ in L[st_:]]
                L.append('')
            L += ['end %s.K%s' % (NS, nm), ''] + ['#print axioms %s.K%s.leaf_%d' % (NS, nm, recs[n]['loc']) for n in rs]
            if DEGKEY:
                L += ['#print axioms %s.K%s.lfd_%d' % (NS, nm, recs[n]['loc']) for n in rs if recs[n]['leaf']['chart'] != 'W0']
            if SESBLK:
                L += ['#print axioms %s.K%s.lfs_%d' % (NS, nm, recs[n]['loc']) for n in rs if recs[n]['leaf']['chart'] != 'W0']
            if DEGX:
                L += ['#print axioms %s.K%s.lfx_%d' % (NS, nm, recs[n]['loc']) for n in rs]
            with open(os.path.join(outd, 'K%s.lean' % nm), 'w') as f:
                f.write('\n'.join(L) + '\n')
    def hcov_lines(Kc):

        body = ('UREC.covChkN ys i GNC GNH CSR HSR (trees.getD i (.cut (.lf 0)))' if NTGROUPS else 'UREC.covChkWZ ls i (trees.getD i (.lf 0)) CSR HSR')
        cc = list(range(0, Kc, COVCH)) + [Kc]
        out = []
        for j_ in range(len(cc) - 1):
            out += ['theorem hcv_%d : (List.range\' %d %d).all (fun i => %s) = true := by decide +kernel' % (j_, cc[j_], cc[j_ + 1] - cc[j_], body), '']
        ex_ = 'hcv_0'
        for j_ in range(1, len(cc) - 1):
            ex_ = '(UREC.allRange_cat %s hcv_%d)' % (ex_, j_)
        out += ['theorem hcov : (List.range %d).all (fun i => %s) = true := by' % (Kc, body), '  rw [List.range_eq_range\']',
                '  exact %s' % ex_]
        return out

    def cutify(L, wz=False):

        out = []
        for x in L:
            x = x.replace('(trees.getD i (.lf 0)) CSR HSR', '(trees.getD i (.lf 0)) (UREC.dblZ CSR) (UREC.dblN HSR)')
            x = x.replace('UREC.covChkWZ ls', 'UREC.covChkWZC ls')
            x = x.replace('UREC.covChkW ls', 'UREC.covChkWC ls').replace('UREC.covChkX ls', 'UREC.covChkXC ls')
            x = x.replace('def trees : List UREC.CovT', 'def trees : List UREC.CovC')
            x = x.replace('UREC.pieceOfLeavesWZ inR', 'UREC.pieceOfLeavesWZC inR')
            x = x.replace('UREC.pieceOfLeavesW inR', 'UREC.pieceOfLeavesWC inR').replace('UREC.pieceOfLeavesX inR', 'UREC.pieceOfLeavesXC inR')
            out.append(x)
        return ['import UREC.CovCutWZ1' if wz else 'import UREC.CovCutV1'] + out

    for nm, g, rs in chunks:
        if nm[0] != 'w':
            continue
        L = ['import UREC.KeyUV1'] + (['import UREC.KeyDegV1'] if DEGKEY else []) + (['import UREC.LNSes.KeyDXV1'] if DEGX else []) + (['import UREC.LNC5L.KeyC5LV1'] if C5KEY else []) + (['import UREC.LNSes.KeySW2V1'] if SESW2 else []) + ['import %s.R%s' % (NS, nm)] + HDR + [
            '/-! # %s.X%s (dapT1b1; py/gen_urec_region_v9.py): extended-key (UREC.KeyU.kapU) W2 block discs of the records of %s.R%s -/' % (NS, nm, NS, nm), '',
            'namespace %s.X%s' % (NS, nm), '', 'open PTM PTMCore1 NECK1.CellGlue3 NECK1.CellGlue4 D3Mult.D3Inst %s.R%s' % (NS, nm), '']
        for loc, n in enumerate(rs):
            lm = recs[n]['leaf']['mod']
            T_, Fall_ = blockF[n]
            L.append('noncomputable abbrev hFU_%d : List (ℤ × ℤ × ℕ) := [%s]' % (loc, ', '.join('(%d, %d, %d)' % x for x in Fall_)))
            L.append('theorem hFbU_%d : UREC.PairKey.hullB %s tF_%d hFU_%d = true := by decide +kernel' % (loc, LAY, loc, loc))
            L.append('noncomputable def ezb_%d : List (Option DZ) := [%s]' % (loc, ', '.join(G5.zlit(Z) for Z in ezb[n])))
            L.append('theorem hib_%d : NECK1.CellGlue4.inclAll (UREC.KeyU.blockEncU 96 %d hFU_%d) ezb_%d = true := by decide +kernel' % (loc, T_, loc, loc))
            L.append('theorem hb_%d : ∀ (P : ℕ → ℝ) (u2 u3 : ℂ) (X : D3Sol), NECK1H.GlueOP.memTL %s %s.CS %s.HS KU_%d tU_%d KF_%d tF_%d P '
                     '(CHTail.LN.lnW2Kind.zOf P u2 u3 X) → ∀ m, encMemZ (ezb_%d.getD m none) (UREC.KeyU.kapU (47 + m) P u2 u3 X) :=' % (loc, LAY, lm, lm, loc, loc, loc, loc, loc))
            L.append('  fun P u2 u3 X hz => UREC.KeyU.blockEncZ hib_%d (UREC.KeyU.blockEncU_mem hL %s.box_ok hFU_%d '
                     '(by show hFU_%d.length ≤ KF_%d.m; rw [hmF_%d]; decide) hFbU_%d %d hz)' % (loc, lm, loc, loc, loc, loc, loc, T_))

            if DEGKEY and ezd[n]:
                ua, uc, ur = degArgs[n][1]
                L.append('theorem hUb_%d : baseB %s (tU_%d.cen.getD 0 (0, 0)) (tU_%d.rad.getD 0 0) (%d) (%d) %d = true := by decide +kernel' % (
                    loc, LAY, loc, loc, ua, uc, ur))
                L.append('noncomputable def ezd_%d : List (Option DZ) := [%s]' % (loc, ', '.join(G5.zlit(Z) for Z in ezd[n])))
                L.append('theorem hid_%d : inclAll (UREC.KeyDeg.degW2 %s (ofBase 96 (%d) (%d) %d)) ezd_%d = true := by decide +kernel' % (
                    loc, ' '.join('(UREC.PairKey.fD 96 hFU_%d %d)' % (loc, k_) for k_ in (0, 1, 3)), ua, uc, ur, loc))
                L.append('theorem hd_%d : ∀ (P : ℕ → ℝ), IvMem (ivOf CSc HSc) P → ∀ (u2 u3 : ℂ) (X : D3Sol), NECK1H.GlueOP.memTL %s %s.CS %s.HS '
                         'KU_%d tU_%d KF_%d tF_%d P (CHTail.LN.lnW2Kind.zOf P u2 u3 X) → ∀ j, encMemZ (ezd_%d.getD j none) (UREC.KeyDeg.degC j u3 X) :='
                         % (loc, LAY, lm, lm, loc, loc, loc, loc, loc))
                L.append('  fun P hI u2 u3 X hz => UREC.KeyU.blockEncZ hid_%d (UREC.KeyDeg.degW2_memTL hL %s.box_ok hD_%d hFU_%d (by decide) '
                         '(by show hFU_%d.length ≤ KF_%d.m; rw [hmF_%d]; decide) hFbU_%d (%d, %d, %d) (by rw [hG2_%d]; decide) hUb_%d hI hz)' % (
                             loc, lm, loc, loc, loc, loc, loc, loc, ua, uc, ur, loc, loc))

            if DEGX and ezx[n]:
                L.append('noncomputable def ezx_%d : List (Option DZ) := [%s]' % (loc, ', '.join(G5.zlit(Z) for Z in ezx[n])))
                L.append('theorem hix_%d : inclAll (UREC.KeyDX.degXL (UREC.PairKey.fD 96 hFU_%d 1) (UREC.PairKey.fD 96 hFU_%d 2) '
                         '(UREC.PairKey.fD 96 hFU_%d 4)) ezx_%d = true := by decide +kernel' % (loc, loc, loc, loc, loc))
                L.append('theorem hx_%d : ∀ (P : ℕ → ℝ), IvMem (ivOf CSc HSc) P → ∀ (u2 u3 : ℂ) (X : D3Sol), NECK1H.GlueOP.memTL %s %s.CS %s.HS '
                         'KU_%d tU_%d KF_%d tF_%d P (CHTail.LN.lnW2Kind.zOf P u2 u3 X) → ∀ j, encMemZ (ezx_%d.getD j none) (UREC.KeyDX.degX j u3 X) :='
                         % (loc, LAY, lm, lm, loc, loc, loc, loc, loc))
                L.append('  fun P hI u2 u3 X hz => UREC.KeyU.blockEncZ hix_%d (UREC.KeyDX.degXW2_memTL hL %s.box_ok hFU_%d (by decide) '
                         '(by show hFU_%d.length ≤ KF_%d.m; rw [hmF_%d]; decide) hFbU_%d hI hz)' % (loc, lm, loc, loc, loc, loc, loc))

            if SESW2 and ezs[n]:
                L.append('noncomputable def ezs_%d : List (Option DZ) := [%s]' % (loc, ', '.join(G5.zlit(Z) for Z in ezs[n])))
                L.append('theorem his_%d : inclAll (UREC.KeySW2.sesW2L 96 (ivOf CSc HSc) hFU_%d) ezs_%d = true := by decide +kernel' % (
                    loc, loc, loc))
                L.append('theorem hs_%d : ∀ (P : ℕ → ℝ), IvMem (ivOf CSc HSc) P → ∀ (u2 u3 : ℂ) (X : D3Sol), NECK1H.GlueOP.memTL %s %s.CS %s.HS '
                         'KU_%d tU_%d KF_%d tF_%d P (CHTail.LN.lnW2Kind.zOf P u2 u3 X) → ∀ j, encMemZ (ezs_%d.getD j none) (UREC.KeyDS.sesB j P u2 u3 X) :='
                         % (loc, LAY, lm, lm, loc, loc, loc, loc, loc))
                L.append('  fun P hI u2 u3 X hz => UREC.KeyU.blockEncZ his_%d (UREC.KeySW2.sesW2_mem hL %s.box_ok hFU_%d '
                         '(by show hFU_%d.length ≤ KF_%d.m; rw [hmF_%d]; decide) hFbU_%d hI hz)' % (loc, lm, loc, loc, loc, loc, loc))
        L += ['', 'end %s.X%s' % (NS, nm), ''] + ['#print axioms %s.X%s.hb_%d' % (NS, nm, loc) for loc in range(len(rs))]
        if SESW2:
            L += ['#print axioms %s.X%s.hs_%d' % (NS, nm, loc) for loc, n in enumerate(rs) if ezs[n]]
        if DEGKEY:
            L += ['#print axioms %s.X%s.hd_%d' % (NS, nm, loc) for loc, n in enumerate(rs) if ezd[n]]
        if DEGX:
            L += ['#print axioms %s.X%s.hx_%d' % (NS, nm, loc) for loc, n in enumerate(rs) if ezx[n]]
        with open(os.path.join(outd, 'X%s.lean' % nm), 'w') as f:
            f.write('\n'.join(L) + '\n')

    keyty_u = 'UREC.KeyDX.kapDX' if DEGX else ('UREC.KeyDS.kapDS' if SESBLK else ('UREC.KeyDeg.kapD' if DEGKEY else 'UREC.KeyU.kapU'))
    lfpre_u = 'lfx' if DEGX else ('lfs' if SESBLK else ('lfd' if DEGKEY else 'lfk'))
    if C5KEY:
        keyty_u, lfpre_u = 'UREC.LNC5L.KeyC5L.kapDC5', 'lfc'
    if NTGROUPS:
        for g, u in sorted(unions.items()):
            c = u['cls']
            tk = ['%s.K%s' % (NS, recs[n]['nm']) for n in u['trec']]
            NL = ['import UREC.PinGlueV1', 'import UREC.LNNT.PinNTCutV1'] + ['import %s' % m for m in dict.fromkeys(tk)] + HDR + [
                '/-! # %s.N%d (dapT1b1b; py/gen_urec_region_v11j.py): NT class %s on block %d = ONE union leaf over the NT box of the block: '
                '%d tiles (K-module keyed leaves), tile cover by a cut tree (UREC.tileCovCB), hull key discs (UREC.LeafWZK.unionPinP), '
                'LN box = %s; UREC.LeafWZN.ofPin (pin box = cover box = the block) -/' % (
                    NS, g, labels[c], u['bi'], len(u['trec']), 'the region box' if u['lnreg'] else 'the LN hull of the block in the region'),
                '', 'namespace %s.N%d' % (NS, g), '', 'open PTM PTMCore1 CHTail.LC CHTail.GK %s.UReg' % NS, '',
                'noncomputable abbrev GC : List ℤ := [%s]' % ', '.join('(%d : ℤ)' % v for v in u['G'][0]),
                'noncomputable abbrev GH : List ℕ := [%s]' % ', '.join('(%d : ℕ)' % v for v in u['G'][1]),
                'noncomputable abbrev CSg : List ℤ := [%s]' % ', '.join('(%d : ℤ)' % v for v in u['LN'][0]),
                'noncomputable abbrev HSg : List ℕ := [%s]' % ', '.join('(%d : ℕ)' % v for v in u['LN'][1]), '']
            for i, n in enumerate(u['trec']):
                lm_ = recs[n]['leaf']['mod']
                NL += ['noncomputable def t_%d : UREC.PinTile 96 CHTail.LN.Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) %s UREC.PinNT.ntPins :=' % (i, keyty_u),
                       '  ⟨%s.K%s.%s_%d, %s.CS, %s.HS, fun _ _ h => h⟩' % (NS, recs[n]['nm'], lfpre_u, recs[n]['loc'], lm_, lm_)]
            NL += ['', 'noncomputable def ts : List (UREC.PinTile 96 CHTail.LN.Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) %s UREC.PinNT.ntPins) := [%s]' % (
                       keyty_u, ', '.join('t_%d' % i for i in range(len(u['trec'])))), '',
                   'noncomputable def tree : UREC.CovC := %s' % cut_tree_lean(u['tree']), '',
                   'theorem htree : UREC.tileCovCB (ts.map UREC.PinTile.box) tree (UREC.dblZ GC) (UREC.dblN GH) = true := by decide +kernel', '',
                   'noncomputable def EZu : List (Option NECK1.CellGlue4.DZ) := [%s]' % ', '.join(G5.zlit(Z) for Z in uez[g]), '',
                   'theorem hezB : (ts.map (fun t => UREC.ezInclB t.x.EZ EZu)).all id = true := by decide +kernel', '',
                   'theorem hez : ∀ t ∈ ts, UREC.ezInclB t.x.EZ EZu = true := by',
                   '  intro t ht',
                   '  have h := List.all_eq_true.mp hezB _ (List.mem_map.mpr ⟨t, ht, rfl⟩)',
                   '  simpa using h', '',
                   'theorem hcntB : (ts.map (fun t => decide (1 ≤ t.x.l.cnt))).all id = true := by decide +kernel', '',
                   'theorem hcnt : ∀ t ∈ ts, 1 ≤ t.x.l.cnt := by',
                   '  intro t ht',
                   '  have h := List.all_eq_true.mp hcntB _ (List.mem_map.mpr ⟨t, ht, rfl⟩)',
                   '  simpa using h', '']
            if u['lnreg']:
                hbb_ = '(fun _ hR _ => hR.1)'
                csn_, hsn_ = 'CSR', 'HSR'
            else:
                NL += ['theorem hLNH : UREC.PinNT.boxLNofNTB 96 CSR HSR GC GH CSg HSg = true := by decide +kernel', '']
                hbb_ = '(fun P hR hG => UREC.PinNT.inBox_of_ntPins hLNH hR.2.1 hR.2.2 hR.1 hG)'
                csn_, hsn_ = 'CSg', 'HSg'
            NL += ['/-- **the union leaf of class %s on block %d** (metadata: class %d, its LN box, EZu) -/' % (labels[c], u['bi'], c),
                   'noncomputable def lfu : UREC.LeafWZK 96 CHTail.LN.Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) %s :=' % keyty_u,
                   '  UREC.LeafWZK.unionPinP ts t_0.x %d %s %s EZu 1 GC GH (UREC.cover_of_tileCovCB htree) hcnt hez %s' % (c, csn_, hsn_, hbb_),
                   '    (fun _ _ => false) (fun _ _ h => absurd h (by simp))', '',
                   '/-- the union leaf with its pin box and cover box (the block) -/',
                   'noncomputable def lfn : UREC.LeafWZN 96 CHTail.LN.Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) %s UREC.PinNT.ntPins :=' % keyty_u,
                   '  UREC.LeafWZN.ofPin lfu GC GH (fun _ _ => Iff.rfl)', '',
                   'end %s.N%d' % (NS, g), '', '#print axioms %s.N%d.lfu' % (NS, g), '#print axioms %s.N%d.lfn' % (NS, g)]
            if PACKN:
                NPACK.setdefault(c, []).append(NL)
            else:
                with open(os.path.join(outd, 'N%d.lean' % g), 'w') as f:
                    f.write('\n'.join(NL) + '\n')
        for c_, nls_ in sorted(NPACK.items()):
            imps_, body_ = [], []
            for NL_ in nls_:
                k_ = 0
                while k_ < len(NL_) and NL_[k_].startswith('import '):
                    k_ += 1
                assert NL_[k_:k_ + len(HDR)] == HDR
                imps_ += NL_[:k_]
                body_ += NL_[k_ + len(HDR):]
            with open(os.path.join(outd, 'NC%d.lean' % c_), 'w') as f:
                f.write('\n'.join(list(dict.fromkeys(imps_)) + HDR + body_) + '\n')
    for c, u in (sorted(unions.items()) if not NTGROUPS else []):
        tk = ['%s.K%s' % (NS, recs[n]['nm']) for n in u['trec']]
        if u.get('tr'):
            NL = ['import UREC.PinGlueV1', 'import UREC.LNZ4.PinTRCutV1'] + ['import %s' % m for m in dict.fromkeys(tk)] + HDR + [
                '/-! # %s.N%d (dapT1b1b; patch_sm9_tru_v2): TR class %s = ONE union leaf over the TR box G of the region: '
                '%d tiles (K-module keyed leaves), tile cover by a cut tree in TR coordinates (UREC.tileCovCB), hull key discs '
                '(UREC.LeafWZK.unionPinP at UREC.PinTR.trPins) -/' % (NS, c, labels[c], len(u['trec'])),
                '', 'namespace %s.N%d' % (NS, c), '', 'open PTM PTMCore1 CHTail.LC CHTail.GK %s.UReg' % NS, '',
                'noncomputable abbrev GC : List ℤ := [%s]' % ', '.join('(%d : ℤ)' % v for v in u['G'][0]),
                'noncomputable abbrev GH : List ℕ := [%s]' % ', '.join('(%d : ℕ)' % v for v in u['G'][1]), '']
            for i, n in enumerate(u['trec']):
                lm_ = recs[n]['leaf']['mod']
                NL += ['noncomputable def t_%d : UREC.PinTile 96 CHTail.LN.Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) %s UREC.PinTR.trPins :=' % (i, keyty_u),
                       '  ⟨%s.K%s.%s_%d, %s.CS, %s.HS, fun _ _ h => h⟩' % (NS, recs[n]['nm'], lfpre_u, recs[n]['loc'], lm_, lm_)]
            NL += ['', 'noncomputable def ts : List (UREC.PinTile 96 CHTail.LN.Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) %s UREC.PinTR.trPins) := [%s]' % (
                       keyty_u, ', '.join('t_%d' % i for i in range(len(u['trec'])))), '',
                   'noncomputable def tree : UREC.CovC := %s' % cut_tree_lean(u['tree']), '',
                   'theorem htree : UREC.tileCovCB (ts.map UREC.PinTile.box) tree (UREC.dblZ GC) (UREC.dblN GH) = true := by decide +kernel', '',
                   'noncomputable def EZu : List (Option NECK1.CellGlue4.DZ) := [%s]' % ', '.join(G5.zlit(Z) for Z in uez[c]), '',
                   'theorem hezB : (ts.map (fun t => UREC.ezInclB t.x.EZ EZu)).all id = true := by decide +kernel', '',
                   'theorem hez : ∀ t ∈ ts, UREC.ezInclB t.x.EZ EZu = true := by',
                   '  intro t ht',
                   '  have h := List.all_eq_true.mp hezB _ (List.mem_map.mpr ⟨t, ht, rfl⟩)',
                   '  simpa using h', '',
                   'theorem hcntB : (ts.map (fun t => decide (1 ≤ t.x.l.cnt))).all id = true := by decide +kernel', '',
                   'theorem hcnt : ∀ t ∈ ts, 1 ≤ t.x.l.cnt := by',
                   '  intro t ht',
                   '  have h := List.all_eq_true.mp hcntB _ (List.mem_map.mpr ⟨t, ht, rfl⟩)',
                   '  simpa using h', '',
                   'theorem hGB : UREC.PinTR.boxTRInB 96 CSR HSR GC GH = true := by decide +kernel', '',
                   '/-- **the union leaf of TR class %s** (metadata: class %d, the region box, EZu) -/' % (labels[c], c),
                   'noncomputable def lfu : UREC.LeafWZK 96 CHTail.LN.Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) %s :=' % keyty_u,
                   '  UREC.LeafWZK.unionPinP ts t_0.x %d CSR HSR EZu 1 GC GH (UREC.cover_of_tileCovCB htree) hcnt hez (fun _ hR _ => hR.1)' % c,
                   '    (fun C H => UREC.PinTR.boxTRInB 96 C H GC GH) (fun C H h P hR hP => UREC.PinTR.inBox_trPins_of_boxTRInB h hR.2.1 hR.2.2 hP)', '',
                   'end %s.N%d' % (NS, c), '', '#print axioms %s.N%d.lfu' % (NS, c), '#print axioms %s.N%d.hGB' % (NS, c)]
            if u.get('pin') == 'c5l':
                NL = [x_.replace('UREC.PinTR.trPins', 'UREC.PinC5L.c5lPins').replace('UREC.PinTR.inBox_trPins_of_boxTRInB', 'UREC.PinC5L.inBox_c5lPins_of_boxC5LInB')
                      .replace('UREC.PinTR.boxTRInB', 'UREC.PinC5L.boxC5LInB').replace('import UREC.LNZ4.PinTRCutV1', 'import UREC.LNC5L.PinC5LCutV1')
                      .replace('TR class', 'C5Lp class').replace('TR coordinates', 'C5Lp coordinates').replace('TR box G', 'C5Lp box G') for x_ in NL]
            if C5KEY:
                NL = ['import UREC.LNC5L.KeyC5LV1'] + NL
            with open(os.path.join(outd, 'N%d.lean' % c), 'w') as f:
                f.write('\n'.join(NL) + '\n')
            continue
        NL = ['import UREC.UnionWZKV1', 'import UREC.LNNT.PinNTCutV1'] + ['import %s' % m for m in dict.fromkeys(tk)] + HDR + [
            '/-! # %s.N%d (dapT1b1b; py/gen_urec_region_v11i.py): NT class %s = ONE union leaf over the NT box G of the region: '
            '%d tiles (K-module keyed leaves), tile cover in NT coordinates, hull key discs (UREC.LeafWZK.unionPin) -/' % (
                NS, c, labels[c], len(u['trec'])),
            '', 'namespace %s.N%d' % (NS, c), '', 'open PTM PTMCore1 CHTail.LC CHTail.GK %s.UReg' % NS, '',
            'noncomputable abbrev GC : List ℤ := [%s]' % ', '.join('(%d : ℤ)' % v for v in u['G'][0]),
            'noncomputable abbrev GH : List ℕ := [%s]' % ', '.join('(%d : ℕ)' % v for v in u['G'][1]), '']
        for i, n in enumerate(u['trec']):
            lm_ = recs[n]['leaf']['mod']
            NL += ['noncomputable def t_%d : UREC.PinTile 96 CHTail.LN.Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) %s UREC.PinNT.ntPins :=' % (i, keyty_u),
                   '  ⟨%s.K%s.%s_%d, %s.CS, %s.HS, fun _ _ h => h⟩' % (NS, recs[n]['nm'], lfpre_u, recs[n]['loc'], lm_, lm_)]
        NL += ['', 'noncomputable def ts : List (UREC.PinTile 96 CHTail.LN.Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) %s UREC.PinNT.ntPins) := [%s]' % (
                   keyty_u, ', '.join('t_%d' % i for i in range(len(u['trec'])))), '',
               'noncomputable def tree : UREC.CovT := %s' % tile_tree_lean(u['tree']), '',
               'theorem htree : UREC.tileCovB (ts.map UREC.PinTile.box) tree GC GH = true := by decide +kernel', '',
               'noncomputable def EZu : List (Option NECK1.CellGlue4.DZ) := [%s]' % ', '.join(G5.zlit(Z) for Z in uez[c]), '',
               'theorem hezB : (ts.map (fun t => UREC.ezInclB t.x.EZ EZu)).all id = true := by decide +kernel', '',
               'theorem hez : ∀ t ∈ ts, UREC.ezInclB t.x.EZ EZu = true := by',
               '  intro t ht',
               '  have h := List.all_eq_true.mp hezB _ (List.mem_map.mpr ⟨t, ht, rfl⟩)',
               '  simpa using h', '',
               'theorem hcntB : (ts.map (fun t => decide (1 ≤ t.x.l.cnt))).all id = true := by decide +kernel', '',
               'theorem hcnt : ∀ t ∈ ts, 1 ≤ t.x.l.cnt := by',
               '  intro t ht',
               '  have h := List.all_eq_true.mp hcntB _ (List.mem_map.mpr ⟨t, ht, rfl⟩)',
               '  simpa using h', '',
               'theorem hGB : UREC.PinNT.boxNTInB 96 CSR HSR GC GH = true := by decide +kernel', '',
               '/-- **the union leaf of class %s** (metadata: class %d, the region box, EZu) -/' % (labels[c], c),
               'noncomputable def lfu : UREC.LeafWZK 96 CHTail.LN.Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) %s :=' % keyty_u,
               '  UREC.LeafWZK.unionPin ts t_0.x %d CSR HSR EZu 1 GC GH tree htree hcnt hez (fun _ hR _ => hR.1)' % c,
               '    (fun C H => UREC.PinNT.boxNTInB 96 C H GC GH) (fun C H h P hR hP => UREC.PinNT.inBox_ntPins_of_boxNTInB h hR.2.1 hR.2.2 hP)', '',
               'end %s.N%d' % (NS, c), '', '#print axioms %s.N%d.lfu' % (NS, c), '#print axioms %s.N%d.hGB' % (NS, c)]
        with open(os.path.join(outd, 'N%d.lean' % c), 'w') as f:
            f.write('\n'.join(NL) + '\n')
    cpos = {e_: p_ for p_, e_ in enumerate(cents)}

    def tree_lean_c(t):
        if t[0] == 'union':
            return '.lf %d' % cpos[('u', t[1])]
        if t[0] == 'lf':
            return '.lf %d' % cpos[('r', t[1])]
        if t[0] == 'cut':
            return '.cut %d (%d) %d (%d) %d (%s) (%s)' % (t[1], t[2], t[3], t[4], t[5], tree_lean_c(t[6]), tree_lean_c(t[7]))
        return '.sp %d (%s) (%s)' % (t[1], tree_lean_c(t[2]), tree_lean_c(t[3]))

    pcls = sorted(set(r['cls'] for r in recs if r['leaf']['chart'] == 'PAIR'))
    if has_crn:
        cnt = [2 if i in pcls else 1 for i in range(K)]
        tot = sum(cnt)
        final = 'PieceWZK' if tot >= 120 else 'MechWZK'
        L = ['import UREC.KitWZ1', 'import UREC.KitWFactsV1', 'import UREC.KitWZKV1', 'import UREC.KeyUV1'] + (['import UREC.KeyDegV1'] if DEGKEY else []) + (['import UREC.LNSes.KeyDSV1'] if SESBLK else []) + (['import UREC.LNSes.KeyDXV1'] if DEGX else []) + (['import UREC.LNC5L.KeyC5LV1'] if C5KEY else []) + ['import UREC.CertSplitV1'] + (['import UREC.PinGlueV1'] if NTGROUPS else []) + ['import %s.W%s' % (NS, nm) for nm, g, rs in chunks if nm[0] not in ('p', 'k')] + ['import %s.X%s' % (NS, nm) for nm, g, rs in chunks if nm[0] == 'w'] +             ['import %s.%s%s' % (NS, 'P' if nm[0] == 'p' else ('K' if nm[0] == 'k' else 'E'), nm) for nm, g, rs in chunks] +             ['import %s.T%s' % (NS, nm) for nm, g, rs in chunks if nm[0] not in ('p', 'k')] + (['import %s.NC%d' % (NS, c_) for c_ in sorted(set(u_['cls'] for u_ in unions.values()))] if (PACKN and NTGROUPS) else ['import %s.N%d' % (NS, c_) for c_ in sorted(unions)]) + HDR + [
            '/-! # %s.%s (dapT1b1; py/gen_urec_region_v7.py): WITNESS-KILL WEIGHTED %s over region %s: %d records, %d classes '
            '(%d pair classes, counts sum %d), %d cross-class pairZB entries -/' % (
                NS, final, 'union piece' if tot >= 120 else 'union MECHANICS (sum < 120)', RT, nrec, K, len(pcls), tot, npair), '',
            'namespace %s.%s' % (NS, final), '', 'open PTM PTMCore1 CHTail.LC CHTail.GK %s.UReg' % NS, '',
            'noncomputable abbrev inR : (ℕ → ℝ) → Prop := NECK1H.Cell.cellBase CSR HSR', '',
            'theorem hpos : ∀ P, inR P → 0 < P 0 ∧ 0 < P 1 := fun _ hP => ⟨hP.2.1, hP.2.2⟩', '',
            ('noncomputable def ys : List (UREC.LeafWZN 96 CHTail.LN.Rel_LN memU inR %s UREC.PinNT.ntPins) := [' if NTGROUPS else
             'noncomputable def xs : List (UREC.LeafWZK 96 CHTail.LN.Rel_LN memU inR %s) := [') % (
                ('UREC.LNC5L.KeyC5L.kapDC5' if C5KEY else 'UREC.KeyDX.kapDX') if DEGX else ('UREC.KeyDS.kapDS' if SESBLK else ('UREC.KeyDeg.kapD' if DEGKEY else 'UREC.KeyU.kapU')))]
        items = []
        wdefs = {}
        triv0 = '[] (fun _ _ _ _ _ _ _ j => by rw [List.getD_eq_default _ _ (by simp)]; trivial)'
        for e_ in cents:
            if e_[0] == 'u':
                items.append('  %s.N%d.%s' % (NS, e_[1], 'lfn' if NTGROUPS else 'lfu'))
                continue
            n = e_[1]
            r = recs[n]
            nm, loc = r['nm'], r['loc']
            if nm[0] == 'k':
                items.append('  %s.K%s.%s_%d' % (NS, nm, ('lfc' if C5KEY else 'lfx') if DEGX else ('lfs' if SESBLK else ('lfd' if DEGKEY else 'lfk')), loc))
            elif nm[0] == 'p':
                items.append('  UREC.KeyU.LeafWZK.ofLeafWZ0 (UREC.LeafWZ.ofLeafW %s.P%s.leaf_%d)' % (NS, nm, loc))
            else:
                lf = ('(UREC.LeafWZ.ofLeafW (UREC.LeafW.ofLeafX (UREC.LeafX.ofRec2 (CE := %s.R%s.CSc) (HE := %s.R%s.HSc) '
                      '%s.R%s.rec_%d %d %s.E%s.ez_%d hpos %s.T%s.tin_%d %s.E%s.z_%d) hUuniq))' % (
                          NS, nm, NS, nm, NS, nm, loc, r['cls'], NS, nm, loc, NS, nm, loc, NS, nm, loc))
                if is_w2r(r['leaf']):
                    lf = '(SM1K.W2Z.ofRecZ (CE := %s.R%s.CSc) (HE := %s.R%s.HSc) %s.R%s.rec_%d %d %s.E%s.ez_%d hpos %s.T%s.tin_%d %s.E%s.z_%d hUuniq)' % (
                        NS, nm, NS, nm, NS, nm, loc, r['cls'], NS, nm, loc, NS, nm, loc, NS, nm, loc)
                if nm[0] == 'w':
                    it = 'UREC.KeyU.LeafWZK.ofLeafWZU %s %s.X%s.ezb_%d (fun P _ _ u2 u3 X hz => %s.X%s.hb_%d P u2 u3 X hz)' % (
                        lf, NS, nm, loc, NS, nm, loc)
                    if DEGKEY and ezd[n]:
                        it = ('UREC.KeyDeg.LeafWZK.ofKU (%s) %s.X%s.ezd_%d (fun P hR hLf u2 u3 X hz => %s.X%s.hd_%d P '
                              '(NECK1.CellGlue3.ivMem_of_cellBase (by decide) ⟨hLf, hR.2.1, hR.2.2⟩) u2 u3 X hz)' % (it, NS, nm, loc, NS, nm, loc))
                    elif DEGKEY:
                        it = 'UREC.KeyDeg.LeafWZK.ofKU (%s) %s' % (it, triv0)
                    if SESBLK and SESW2 and ezs[n]:
                        it = ('UREC.KeyDS.LeafWZK.ofKD (%s) %s.X%s.ezs_%d (fun P hR hLf u2 u3 X hz => %s.X%s.hs_%d P '
                              '(NECK1.CellGlue3.ivMem_of_cellBase (by decide) ⟨hLf, hR.2.1, hR.2.2⟩) u2 u3 X hz)' % (it, NS, nm, loc, NS, nm, loc))
                    elif SESBLK:
                        it = 'UREC.KeyDS.LeafWZK.ofKD (%s) %s' % (it, triv0)
                    if DEGX and ezx[n]:
                        it = ('UREC.KeyDX.LeafWZK.ofKX (%s) %s.X%s.ezx_%d (fun P hR hLf u2 u3 X hz => %s.X%s.hx_%d P '
                              '(NECK1.CellGlue3.ivMem_of_cellBase (by decide) ⟨hLf, hR.2.1, hR.2.2⟩) u2 u3 X hz)' % (it, NS, nm, loc, NS, nm, loc))
                    elif DEGX:
                        it = 'UREC.KeyDX.LeafWZK.ofKX (%s) %s' % (it, triv0)
                    if C5KEY:
                        it = 'UREC.LNC5L.KeyC5L.LeafWZK.ofKC5_none (%s)' % it
                    wdefs.setdefault(nm, []).append((loc, it))
                    items.append('  %s.W%s.lfw_%d' % (NS, nm, loc))
                else:
                    it = 'UREC.KeyU.LeafWZK.ofLeafWZ0 %s' % lf
                    if DEGKEY:
                        it = 'UREC.KeyDeg.LeafWZK.ofKU (%s) %s' % (it, triv0)
                    if SESBLK:
                        it = 'UREC.KeyDS.LeafWZK.ofKD (%s) %s' % (it, triv0)
                    if DEGX:
                        it = 'UREC.KeyDX.LeafWZK.ofKX (%s) %s' % (it, triv0)
                    if C5KEY:
                        it = 'UREC.LNC5L.KeyC5L.LeafWZK.ofKC5_none (%s)' % it
                    wdefs.setdefault(nm, []).append((loc, it))
                    items.append('  %s.W%s.lfw_%d' % (NS, nm, loc))
        if NTGROUPS:
            nbth_ = []
            for i_, e_ in enumerate(cents):
                if e_[0] == 'u':
                    continue
                x_ = items[i_].strip()
                nb_ = recnb.get(e_[1])
                if nb_ is None:
                    items[i_] = '  UREC.LeafWZN.ofRec0 (%s)' % x_
                else:
                    nbth_ += ['theorem hnb_%d : UREC.PinNT.boxNTInB 96 (%s).l.md.CS (%s).l.md.HS [%s] [%s] = true := by decide +kernel' % (
                        i_, x_, x_, ', '.join('(%d : ℤ)' % v for v in nb_[0]), ', '.join('(%d : ℕ)' % v for v in nb_[1])), '']
                    items[i_] = '  UREC.LeafWZN.ofRecNT (%s) [%s] [%s] hpos hnb_%d' % (
                        x_, ', '.join('(%d : ℤ)' % v for v in nb_[0]), ', '.join('(%d : ℕ)' % v for v in nb_[1]), i_)
            iy_ = max(j_ for j_, x_ in enumerate(L) if x_.startswith('noncomputable def ys'))
            L[iy_:iy_] = nbth_
        L.append(',\n'.join(items) + ']')

        keyty = ('UREC.LNC5L.KeyC5L.kapDC5' if C5KEY else 'UREC.KeyDX.kapDX') if DEGX else ('UREC.KeyDS.kapDS' if SESBLK else ('UREC.KeyDeg.kapD' if DEGKEY else 'UREC.KeyU.kapU'))
        for nmw, dl in wdefs.items():
            WL = ['import UREC.KitWZ1', 'import UREC.KitWFactsV1', 'import UREC.KitWZKV1', 'import UREC.KeyUV1'] + \
                (['import UREC.KeyDegV1'] if DEGKEY else []) + (['import UREC.LNSes.KeyDSV1'] if SESBLK else []) + \
                (['import UREC.LNSes.KeyDXV1'] if DEGX else []) + (['import UREC.LNC5L.KeyC5LV1'] if C5KEY else []) + \
                ['import %s.%s%s' % (NS, pre_, nmw) for pre_ in (('R', 'E', 'T', 'X') if nmw[0] == 'w' else ('R', 'E', 'T'))] + HDR + [
                '/-! # %s.W%s (dapT1b1b; py/gen_urec_region_v11h.py): the union leaves of chunk %s, one declaration each -/' % (NS, nmw, nmw),
                '', 'namespace %s.W%s' % (NS, nmw), '', 'open PTM PTMCore1 CHTail.LC CHTail.GK %s.UReg' % NS, '',
                'noncomputable abbrev inR : (ℕ → ℝ) → Prop := NECK1H.Cell.cellBase CSR HSR', '',
                'theorem hpos : ∀ P, inR P → 0 < P 0 ∧ 0 < P 1 := fun _ hP => ⟨hP.2.1, hP.2.2⟩', '']
            for locw, itw in dl:
                WL += ['noncomputable def lfw_%d : UREC.LeafWZK 96 CHTail.LN.Rel_LN memU (NECK1H.Cell.cellBase CSR HSR) %s :=' % (locw, keyty),
                       '  ' + itw, '']
            WL += ['end %s.W%s' % (NS, nmw), ''] + ['#print axioms %s.W%s.lfw_%d' % (NS, nmw, locw) for locw, _ in dl]
            with open(os.path.join(outd, 'W%s.lean' % nmw), 'w') as f:
                f.write('\n'.join(WL) + '\n')
        L += ['', 'noncomputable abbrev ls : List (UREC.LeafWZ 96 CHTail.LN.Rel_LN memU inR) := %s' % (
            'ys.map UREC.LeafWZN.lf' if NTGROUPS else 'xs.map UREC.LeafWZK.l')]
        def tree_lean_n(t):
            if t[0] == 'pin':
                return '.pin [%s] (%s)' % (', '.join(str(cpos[('u', g_)]) for g_ in t[1]), cut_tree_lean(t[2]))
            return '.cut (%s)' % tree_lean_c(t)
        if NTGROUPS:
            assert GREG is not None, 'v11j: no NT class in the region (no region NT box)'
            L += ['', 'noncomputable abbrev GNC : List ℤ := [%s]' % ', '.join('(%d : ℤ)' % v for v in GREG[0]),
                  'noncomputable abbrev GNH : List ℕ := [%s]' % ', '.join('(%d : ℕ)' % v for v in GREG[1]), '',
                  'theorem hGB : UREC.PinNT.boxNTInB 96 CSR HSR GNC GNH = true := by decide +kernel', '',
                  'theorem hG : ∀ P, inR P → InBox 96 GNC GNH (UREC.PinNT.ntPins P) :=',
                  '  fun P hR => UREC.PinNT.inBox_ntPins_of_boxNTInB hGB hR.2.1 hR.2.2 hR.1']
        alts = ' | '.join(['rfl'] * nrec)
        L += ['', 'theorem hlen : ls.length = %d := rfl' % ncr, '',
              'noncomputable def cnt : List ℕ := [%s]' % ', '.join(str(c) for c in cnt), '',
              'theorem hcB : (ls.map (fun l => decide (cnt.getD l.md.cls 0 ≤ l.cnt))).all id = true := by decide +kernel', '',
              'theorem hc : ∀ l ∈ ls, cnt.getD l.md.cls 0 ≤ l.cnt := by',
              '  intro l hl',
              '  have h := List.all_eq_true.mp hcB _ (List.mem_map.mpr ⟨l, hl, rfl⟩)',
              '  simpa using h', '',
              ('noncomputable def trees : List UREC.CovN := [%s]' % ', '.join(tree_lean_n(trees[i]) for i in range(K))) if NTGROUPS else
              ('noncomputable def trees : List UREC.CovT := [%s]' % ', '.join(tree_lean_c(trees[i]) for i in range(K))), '',
              ] + hcov_lines(K) + ['', 'noncomputable def rows : List (List (ℕ × (ℕ × ℕ))) := [']
        L.append(',\n'.join('  [%s]' % ', '.join('(%d, (%d, %d))' % (off, m1, m2) for off, (m1, m2) in rows[p])
                            for p in range(ncr)) + ']')

        cuts_ = [0]
        acc_ = 0
        for p_ in range(ncr):
            acc_ += len(rows[p_]) + 1
            if acc_ >= CERTPAIRS and p_ + 1 < ncr:
                cuts_.append(p_ + 1)
                acc_ = 0
        cuts_.append(ncr)
        L += ['', ('noncomputable abbrev ms : List UREC.LeafMetaN := ys.map UREC.LeafWZN.meta' if NTGROUPS else
                   'noncomputable def ms : List UREC.LeafMeta := xs.map UREC.LeafWZK.meta'), '']
        for j_ in range(len(cuts_) - 1):
            L += ['theorem hrc_%d : UREC.%s ms rows %d %d = true := by decide +kernel' % (j_, 'rowsChkN' if NTGROUPS else 'rowsChk', cuts_[j_], cuts_[j_ + 1] - cuts_[j_]), '']
        ex_ = 'hrc_0'
        for j_ in range(1, len(cuts_) - 1):
            ex_ = '(UREC.%s %s hrc_%d)' % ('rowsChkN_cat' if NTGROUPS else 'rowsChk_cat', ex_, j_)
        fn_ = 'rowsChkN' if NTGROUPS else 'rowsChk'
        L += ['theorem hrs_0 : UREC.%s ms rows 0 %d = true := hrc_0' % (fn_, cuts_[1]), '']
        for j_ in range(1, len(cuts_) - 1):
            L += ['theorem hrs_%d : UREC.%s ms rows 0 %d = true :=' % (j_, fn_, cuts_[j_ + 1]),
                  '  UREC.%s_cat (a := 0) (n := %d) (m := %d) hrs_%d hrc_%d' % (fn_, cuts_[j_], cuts_[j_ + 1] - cuts_[j_], j_ - 1, j_), '']
        ex_ = 'hrs_%d' % (len(cuts_) - 2)
        if NTGROUPS:
            L += ['theorem hrows : UREC.rowsChkN ms rows 0 %d = true := %s' % (ncr, ex_), '',
                  'theorem hleny : ys.length = %d := rfl' % ncr, '',
                  'theorem hglue : UREC.rowsChkN (ys.map UREC.LeafWZN.meta) rows 0 ys.length = true := by',
                  '  rw [hleny]', '  exact hrows', '']
        else:
            L += ['theorem hrows : UREC.rowsChk ms rows 0 %d = true := %s' % (ncr, ex_), '',
                  'theorem hlenms : ms.length = %d := by decide' % ncr, '',
                  'theorem hglue : UREC.certChkU (xs.map UREC.LeafWZK.meta) rows = true :=',
                  '  UREC.certChkU_of_rowsChk (ms := ms) (by rw [hlenms]; decide) (by rw [hlenms]; exact hrows)', '']
        say('v11h: certificate in %d chunks (cuts %s)' % (len(cuts_) - 1, cuts_))
        if tot >= 120:
            L += ['theorem hk : 120 ≤ ∑ i : Fin %d, cnt.getD i.val 0 := by decide' % K, '',
                  '/-- **the weighted witness-kill union piece** -/', 'noncomputable def piece : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) :=',
                  (('  UREC.pieceOfLeavesWZN inR CHTail.LN.Rel_LN memU CSR HSR (fun P hP => hP.1) %d ' if NTGROUPS else
                    '  UREC.pieceOfLeavesWZKC inR CHTail.LN.Rel_LN memU CSR HSR (fun P hP => hP.1) %d ') +
                   (('UREC.LNC5L.KeyC5L.keyLaw_kapDC5' if C5KEY else 'UREC.KeyDX.keyLaw_kapDX') if DEGX else ('UREC.KeyDS.keyLaw_kapDS' if SESBLK else ('UREC.KeyDeg.keyLaw_kapD' if DEGKEY else 'UREC.KeyU.keyLaw_kapU'))) + (' ys (fun i => cnt.getD i 0) hc hk GNC GNH hG trees ' if NTGROUPS else ' xs (fun i => cnt.getD i 0) hc hk trees ') +
                   'hcov rows hglue') % K, '', 'end %s.%s' % (NS, final), '', '#print axioms %s.%s.piece' % (NS, final)]
        else:
            L += ['/-- the weighted witness-kill mechanics of the region (coverage of every class, glue); no piece below 120 -/',
                  ('theorem mech : (List.range %d).all (fun i => UREC.covChkN ys i GNC GNH CSR HSR (trees.getD i (.cut (.lf 0)))) = true ∧' % K
                   if NTGROUPS else 'theorem mech : (List.range %d).all (fun i => UREC.covChkWZ ls i (trees.getD i (.lf 0)) CSR HSR) = true ∧' % K),
                  ('    UREC.rowsChkN (ys.map UREC.LeafWZN.meta) rows 0 ys.length = true ∧ (∀ l ∈ ls, cnt.getD l.md.cls 0 ≤ l.cnt) := ⟨hcov, hglue, hc⟩'
                   if NTGROUPS else
                   '    UREC.certChkU (xs.map UREC.LeafWZK.meta) rows = true ∧ (∀ l ∈ ls, cnt.getD l.md.cls 0 ≤ l.cnt) := ⟨hcov, hglue, hc⟩'), '',
                  'end %s.%s' % (NS, final), '', '#print axioms %s.%s.mech' % (NS, final), '#print axioms %s.%s.ls' % (NS, final)]
        if CUTS:
            L = cutify(L, wz=True)
        with open(os.path.join(outd, '%s.lean' % final), 'w') as f:
            f.write('\n'.join(L) + '\n')
        runmods = [w_.replace('.', '/') + s_ for w_ in sorted(pkw) for s_ in ('', 'Facts')] + (
            [] if SAMEU else [NSPKG + '/%s/U' % RT, NSPKG + '/%s/UFacts' % RT]) + [NSPKG + '/%s/UReg' % RT]
        runmods += [NSPKG + '/%s/B/%s' % (RT, short(m)) for m in sorted(bmod)]
        for nm, g, rs in chunks:
            if nm[0] == 'p':
                runmods.append(NSPKG + '/%s/P%s' % (RT, nm))
            elif nm[0] == 'k':
                runmods.append(NSPKG + '/%s/K%s' % (RT, nm))
            else:
                runmods += [NSPKG + '/%s/R%s' % (RT, nm), NSPKG + '/%s/E%s' % (RT, nm), NSPKG + '/%s/T%s' % (RT, nm)]
                if nm[0] == 'w':
                    runmods.append(NSPKG + '/%s/X%s' % (RT, nm))
                if nm in wdefs:
                    runmods.append(NSPKG + '/%s/W%s' % (RT, nm))
        runmods += ([NSPKG + '/%s/NC%d' % (RT, c_) for c_ in sorted(set(u_['cls'] for u_ in unions.values()))] if (PACKN and NTGROUPS) else [NSPKG + '/%s/N%d' % (RT, c_) for c_ in sorted(unions)])
        runmods.append(NSPKG + '/%s/%s' % (RT, final))
        runmods = more_pack_post(sroot, k_pack_post(sroot, pk_pack_post(sroot, runmods)))
        with open(os.path.join(od, '%s_DEPS.txt' % RT), 'w') as f:
            for m in runmods:
                ds = []
                with open(os.path.join(sroot, m + '.lean')) as g_:
                    for line in g_:
                        if line.startswith(('import UREC.', 'import ' + NSPKG + '.')):
                            ds.append(line.split()[1].replace('.', '/'))
                f.write('%s %s\n' % (m, ' '.join(ds)))
        say('DONE (weighted WZ): %d records, %d chunks, %d classes (pair classes %s, counts sum %d), %d pairZB entries, final %s'
            % (nrec, len(chunks), K, pcls, tot, npair, final))
        summ.close()
        return

    if pcls:
        cnt = [2 if i in pcls else 1 for i in range(K)]
        tot = sum(cnt)
        final = 'PieceW' if tot >= 120 else 'MechW'
        L = ['import UREC.KitW1', 'import UREC.KitWFactsV1'] + \
            ['import %s.%s%s' % (NS, 'P' if nm[0] == 'p' else 'E', nm) for nm, g, rs in chunks] + \
            ['import %s.T%s' % (NS, nm) for nm, g, rs in chunks if nm[0] != 'p'] + HDR + [
            '/-! # %s.%s (dapT1b1; py/gen_urec_region_v5.py): WEIGHTED %s over region %s: %d records, %d classes (%d pair classes, '
            'counts sum %d), %d cross-class pairZB entries -/' % (NS, final, 'union piece' if tot >= 120 else 'union MECHANICS (sum < 120)',
                                                                 RT, nrec, K, len(pcls), tot, npair), '',
            'namespace %s.%s' % (NS, final), '', 'open PTM PTMCore1 CHTail.LC CHTail.GK %s.UReg' % NS, '',
            'noncomputable abbrev inR : (ℕ → ℝ) → Prop := NECK1H.Cell.cellBase CSR HSR', '',
            'theorem hpos : ∀ P, inR P → 0 < P 0 ∧ 0 < P 1 := fun P hP => ⟨hP.2.1, hP.2.2⟩', '',
            'noncomputable def ls : List (UREC.LeafW 96 CHTail.LN.Rel_LN memU inR) := [']
        items = []
        for n, r in enumerate(recs):
            nm, loc = r['nm'], r['loc']
            if nm[0] == 'p':
                items.append('  %s.P%s.leaf_%d' % (NS, nm, loc))
            else:
                items.append('  UREC.LeafW.ofLeafX (UREC.LeafX.ofRec2 (CE := %s.R%s.CSc) (HE := %s.R%s.HSc) %s.R%s.rec_%d %d %s.E%s.ez_%d '
                             'hpos %s.T%s.tin_%d %s.E%s.z_%d) hUuniq' % (NS, nm, NS, nm, NS, nm, loc, r['cls'], NS, nm, loc, NS, nm,
                                                                         loc, NS, nm, loc))
        L.append(',\n'.join(items) + ']')
        alts = ' | '.join(['rfl'] * nrec)
        L += ['', 'theorem hlen : ls.length = %d := rfl' % nrec, '',
              'noncomputable def cnt : List ℕ := [%s]' % ', '.join(str(c) for c in cnt), '',
              'theorem hcB : (ls.map (fun l => decide (cnt.getD l.md.cls 0 ≤ l.cnt))).all id = true := by decide +kernel', '',
              'theorem hc : ∀ l ∈ ls, cnt.getD l.md.cls 0 ≤ l.cnt := by',
              '  intro l hl',
              '  have h := List.all_eq_true.mp hcB _ (List.mem_map.mpr ⟨l, hl, rfl⟩)',
              '  simpa using h', '',
              'noncomputable def trees : List UREC.CovT := [%s]' % ', '.join(tree_lean(trees[i]) for i in range(K)), '',
              'theorem hcov : (List.range %d).all (fun i => UREC.covChkW ls i (trees.getD i (.lf 0)) CSR HSR) = true := by decide +kernel'
              % K, '', 'noncomputable def rows : List (List (ℕ × (ℕ × ℕ))) := [']
        L.append(',\n'.join('  [%s]' % ', '.join('(%d, (%d, %d))' % (off, m1, m2) for off, (m1, m2) in rows[p])
                            for p in range(nrec)) + ']')
        L += ['', 'theorem hglue : UREC.certChkU (ls.map UREC.LeafW.md) rows = true := by decide +kernel', '']
        if tot >= 120:
            L += ['theorem hk : 120 ≤ ∑ i : Fin %d, cnt.getD i.val 0 := by decide' % K, '',
                  '/-- **the weighted union piece** -/', 'noncomputable def piece : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) :=',
                  '  UREC.pieceOfLeavesW inR CHTail.LN.Rel_LN memU CSR HSR (fun P hP => hP.1) %d ls (fun i => cnt.getD i 0) hc hk trees '
                  'hcov rows hglue' % K, '', 'end %s.%s' % (NS, final), '', '#print axioms %s.%s.piece' % (NS, final)]
        else:
            L += ['/-- the weighted mechanics of the region (coverage of every class, glue); no piece below 120 -/',
                  'theorem mech : (List.range %d).all (fun i => UREC.covChkW ls i (trees.getD i (.lf 0)) CSR HSR) = true ∧' % K,
                  '    UREC.certChkU (ls.map UREC.LeafW.md) rows = true ∧ (∀ l ∈ ls, cnt.getD l.md.cls 0 ≤ l.cnt) := ⟨hcov, hglue, hc⟩', '',
                  'end %s.%s' % (NS, final), '', '#print axioms %s.%s.mech' % (NS, final), '#print axioms %s.%s.ls' % (NS, final)]
        if CUTS:
            L = cutify(L)
        with open(os.path.join(outd, '%s.lean' % final), 'w') as f:
            f.write('\n'.join(L) + '\n')
        runmods = [w_.replace('.', '/') + s_ for w_ in sorted(pkw) for s_ in ('', 'Facts')] + (
            [] if SAMEU else [NSPKG + '/%s/U' % RT, NSPKG + '/%s/UFacts' % RT]) + [NSPKG + '/%s/UReg' % RT]
        runmods += [NSPKG + '/%s/B/%s' % (RT, short(m)) for m in sorted(bmod)]
        for nm, g, rs in chunks:
            if nm[0] == 'p':
                runmods.append(NSPKG + '/%s/P%s' % (RT, nm))
            else:
                runmods += [NSPKG + '/%s/R%s' % (RT, nm), NSPKG + '/%s/E%s' % (RT, nm), NSPKG + '/%s/T%s' % (RT, nm)]
        runmods.append(NSPKG + '/%s/%s' % (RT, final))
        runmods = more_pack_post(sroot, k_pack_post(sroot, pk_pack_post(sroot, runmods)))
        with open(os.path.join(od, '%s_DEPS.txt' % RT), 'w') as f:
            for m in runmods:
                ds = []
                with open(os.path.join(sroot, m + '.lean')) as g_:
                    for line in g_:
                        if line.startswith(('import UREC.', 'import ' + NSPKG + '.')):
                            ds.append(line.split()[1].replace('.', '/'))
                f.write('%s %s\n' % (m, ' '.join(ds)))
        say('DONE (weighted): %d records, %d chunks, %d classes (pair classes %s, counts sum %d), %d pairZB entries, final %s'
            % (nrec, len(chunks), K, pcls, tot, npair, final))
        summ.close()
        return

    final = 'Piece' if K == 120 else 'Mech'
    L = ['import UREC.KitV6'] + ['import %s.E%s' % (NS, nm) for nm, g, rs in chunks] + \
        ['import %s.T%s' % (NS, nm) for nm, g, rs in chunks] + HDR + [
        '/-! # %s.%s (dapT1b1; py/gen_urec_region_v1.py): %s over region %s: %d records, %d classes, %d cross-class '
        'pairZB entries -/' % (NS, final, 'the union piece (count 120)' if K == 120 else 'union MECHANICS (no piece: K < 120)',
                               RT, nrec, K, npair), '', 'namespace %s.%s' % (NS, final), '',
        'open PTM PTMCore1 CHTail.LC CHTail.GK %s.UReg' % NS, '',
        'noncomputable abbrev inR : (ℕ → ℝ) → Prop := NECK1H.Cell.cellBase CSR HSR', '',
        'theorem hpos : ∀ P, inR P → 0 < P 0 ∧ 0 < P 1 := fun P hP => ⟨hP.2.1, hP.2.2⟩', '',
        'noncomputable def ls : List (UREC.LeafX 96 CHTail.LN.Rel_LN CHTail.LN.ucInv_LN memU inR) := [']
    items = []
    for n, r in enumerate(recs):
        nm, loc = r['nm'], r['loc']
        items.append('  UREC.LeafX.ofRec2 (CE := %s.R%s.CSc) (HE := %s.R%s.HSc) %s.R%s.rec_%d %d %s.E%s.ez_%d hpos %s.T%s.tin_%d '
                     '%s.E%s.z_%d' % (NS, nm, NS, nm, NS, nm, loc, r['cls'], NS, nm, loc, NS, nm, loc, NS, nm, loc))
    L.append(',\n'.join(items) + ']')
    L += ['', 'theorem hlen : ls.length = %d := rfl' % nrec, '',
          'noncomputable def trees : List UREC.CovT := [%s]' % ', '.join(tree_lean(trees[i]) for i in range(K)), '',
          'theorem hcov : (List.range %d).all (fun i => UREC.covChkX ls i (trees.getD i (.lf 0)) CSR HSR) = true := by decide +kernel'
          % K, '', 'noncomputable def rows : List (List (ℕ × (ℕ × ℕ))) := [']
    L.append(',\n'.join('  [%s]' % ', '.join('(%d, (%d, %d))' % (off, m1, m2) for off, (m1, m2) in rows[p])
                        for p in range(nrec)) + ']')
    L += ['', 'theorem hglue : UREC.certChkU (ls.map UREC.LeafX.md) rows = true := by decide +kernel', '']
    if K == 120:
        g7 = []
        for i in range(K):
            gs = set(GROUP[r['leaf']['chart']] for r in recs if r['cls'] == i)
            assert len(gs) == 1, 'class %d: charts of different n' % i
            g7.append(gs.pop() == 7)
        L += ['noncomputable def g7 : List Bool := [%s]' % ', '.join('true' if x else 'false' for x in g7), '',
              'noncomputable def kd (i : ℕ) : ChartKindB := if g7.getD i false = true then CHTail.LN.lnHRKind else CHTail.LN.lnOKind',
              '', 'theorem hkd : ∀ delta : ℝ, ∀ i, ChartKindBOKLU delta 0 CHTail.LN.Rel_LN CHTail.LN.ucInv_LN (kd i) := by',
              '  intro delta i', '  unfold kd', '  split', '  · exact CHTail.LN.lnHRKind_okLU', '  · exact CHTail.LN.lnOKind_okLU',
              '', 'theorem hn : ∀ l ∈ ls, l.kind.n = (kd l.md.cls).n := by decide +kernel', '',
              '/-- **the union piece** -/', 'noncomputable def piece : RGK1.D3G.PieceC (D3ASM1.Core.LeadCoreSU 1) :=',
              '  UREC.pieceOfLeavesX inR CHTail.LN.Rel_LN CHTail.LN.ucInv_LN memU CSR HSR (fun P hP => hP.1) 120 ls',
              '    (fun i => (kd i).n) kd hkd (fun _ => rfl) hn trees hcov rows hglue hUuniq le_rfl', '',
              'end %s.%s' % (NS, final), '', '#print axioms %s.%s.piece' % (NS, final)]
    else:
        L += ['/-- the mechanics of the region (coverage of the present classes, glue, U uniqueness); no piece below 120 -/',
              'theorem mech : (List.range %d).all (fun i => UREC.covChkX ls i (trees.getD i (.lf 0)) CSR HSR) = true ∧' % K,
              '    UREC.certChkU (ls.map UREC.LeafX.md) rows = true := ⟨hcov, hglue⟩', '',
              'end %s.%s' % (NS, final), '', '#print axioms %s.%s.mech' % (NS, final), '#print axioms %s.UReg.hUuniq' % NS]
    if CUTS:
        L = cutify(L)
    with open(os.path.join(outd, '%s.lean' % final), 'w') as f:
        f.write('\n'.join(L) + '\n')

    runmods = [w_.replace('.', '/') + s_ for w_ in sorted(pkw) for s_ in ('', 'Facts')] + (
            [] if SAMEU else [NSPKG + '/%s/U' % RT, NSPKG + '/%s/UFacts' % RT]) + [NSPKG + '/%s/UReg' % RT]
    runmods += [NSPKG + '/%s/B/%s' % (RT, short(m)) for m in sorted(bmod)]
    for nm, g, rs in chunks:
        runmods += [NSPKG + '/%s/R%s' % (RT, nm), NSPKG + '/%s/E%s' % (RT, nm), NSPKG + '/%s/T%s' % (RT, nm)]
    runmods.append(NSPKG + '/%s/%s' % (RT, final))
    runmods = more_pack_post(sroot, k_pack_post(sroot, pk_pack_post(sroot, runmods)))
    with open(os.path.join(od, '%s_DEPS.txt' % RT), 'w') as f:
        for m in runmods:
            deps = []
            with open(os.path.join(sroot, m + '.lean')) as g_:
                for line in g_:
                    if line.startswith(('import UREC.', 'import ' + NSPKG + '.')):
                        deps.append(line.split()[1].replace('.', '/'))
            f.write('%s %s\n' % (m, ' '.join(deps)))
    say('DONE: %d records, %d chunks, %d bases, %d pairZB entries, R %d %d, %d modules (%s_DEPS.txt), final %s' % (
        nrec, len(chunks), len(bases), npair, R[0], R[1], len(runmods), RT, final))
    summ.close()

if __name__ == '__main__':
    main()

