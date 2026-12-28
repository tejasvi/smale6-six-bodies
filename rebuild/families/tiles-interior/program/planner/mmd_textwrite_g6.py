import ast
import functools
import os
import sys
import time
HERE_ = os.path.dirname(os.path.abspath(__file__))
M25 = os.path.join(HERE_, 'mmd_planwrite_m25.py')
SRC_ = open(M25).read()
CUT_ = SRC_.index('# ------------------------------------------------------------------ Lean text')
NPROC, XCELLS, XMIN = int(os.environ.get('TWP', '8')), int(os.environ.get('XCELLS', '1000')), int(os.environ.get('XMIN', '1500'))
if '--load' not in sys.argv:
    sys.exit('mmd_textwrite_g1: only for finished plans (--load)')
pre_, old_ = SRC_[:CUT_], "    ST = pickle.load(gzip.open(a.load, 'rb'))\n"
assert pre_.count(old_) == 1, 'another m25'
pre_ = pre_.replace(old_, "    from mmpack_v1 import Keep\n    ST = Keep(gzip.open(a.load, 'rb')).load()          # finished cells stay packed\n")
__file__ = M25
exec(compile(pre_, M25, 'exec'), globals())
from mmpack_v1 import ZC, zload
import multiprocessing as mp
import concurrent.futures as cf
import types
import treep_v1 as TP
assert a.closed and a.load, 'only the form with closed checks'
tag = a.tag
FN_ = {'NL', 'pairs_def', 'pairsh', 'V2_l1', 'fits', 'wmax', 'nats_v', 'leaf_text', 'pair_text', 'ltree', 'poles_of', 'sing_text', 'tree_text', 'tree_n', 'tree_proofs', 'sing_textG', 'cases', 'xterm', 'tile_text'}
AS_ = {'PLIST', 'HEAD', 'OPEN', 'LNM', 'CHF', 'SYSC', 'OLDC', 'gname', 'hx', 'encp', 'fl3'}
ln0_, seg_ = SRC_[:CUT_].count('\n'), {}
for nd_ in ast.parse(SRC_).body:
    if nd_.lineno > ln0_:
        n_ = nd_.name if isinstance(nd_, ast.FunctionDef) else nd_.targets[0].id if isinstance(nd_, ast.Assign) and len(nd_.targets) == 1 and isinstance(nd_.targets[0], ast.Name) else None
        if n_ in FN_ or n_ in AS_:
            assert n_ not in seg_, n_
            seg_[n_] = ast.get_source_segment(SRC_, nd_)
assert set(seg_) == FN_ | AS_, (FN_ | AS_) - set(seg_)
znum = lambda v: '(Int.ofNat %s)' % nat(v) if v >= 0 else '(Int.negSucc %s)' % nat(-v - 1)
SPL = {}
SPM = {}
SPS = {}
for a_, b_ in ((" else '', prf)", " else '.eight' if ok_ == 'PairOK5' and i in SPS and cn not in SPS[i] else '.seven' if ok_ == 'PairOK5' and i in SPM and i not in SPS and cn not in SPM[i] else '.six' if ok_ == 'PairOK5' and i in SPL and i not in SPM and i not in SPS and cn not in SPL[i] else '', prf)"), ("{'PairOK5': 'PairOKG', ", "{'PairOK5': 'PairOKG8' if i in SPS else 'PairOKG7' if i in SPM else 'PairOKG6' if i in SPL else 'PairOKG', ")):
    assert seg_['tile_text'].count(a_) == 1, a_
    seg_['tile_text'] = seg_['tile_text'].replace(a_, b_)
GLX = {}
a_ = "        for cn, _ in reversed(gcls[i]):\n            prf = 'List.forall_mem_cons.mpr ⟨%s_ok, %s⟩' % (cn, prf)\n"
assert seg_['tile_text'].count(a_) == 1, a_
seg_['tile_text'] = seg_['tile_text'].replace(a_, "        for cn, _ in reversed(gcls[i]):\n            prf = 'List.forall_mem_cons.mpr ⟨%s_ok%s, %s⟩' % (cn, '.x' if gnrm[i] == 'GrpOKX' and cn not in GLX.get(i, ()) else '', prf)\n")
for n_ in seg_:
    exec(compile(seg_[n_], 'm25:' + n_, 'exec'), globals())
try:
    import textfast_v2 as TF_
    PAIRSL1_, V2.enc_pairs_gated, V2.enc_cms_gated = TF_.make(V2, PK)
except ImportError:
    TF_ = None
PH_ = {}
un = lambda x: zload(x.b) if isinstance(x, ZC) else x
say = lambda s: print('%s [%.0f s]' % (s, time.time() - t_start), flush=True)

def isgood(c, tubes):
    return c is not None and (tubes or c['pairs'] or c['sings'] or c.get('groups'))

ly0 = None
for r_ in RES:
    if r_[1] is not None:
        c_ = un(r_[1])
        if isgood(c_, un(r_[2]) if r_[2] else []):
            ly0 = c_['ly']
            break
if ly0 is not None:
    POS, CUM = V2.pos_of(ly0)
ENV_ = types.SimpleNamespace(P=P, R=R, KL=KL, SDA=SDA, PDT=PDT, KH=KH)
say('LOADED cells %d, processes %d' % (len(RES), NPROC))

def ph(c):
    d = c.setdefault('dh', c['H']['ly'].d)
    if d not in PH_:
        PH_[d] = (c['H']['ly'],) + tuple(V2.pos_of(c['H']['ly']))
    return d

def cxy(t):
    if 'cx' not in t and TF_ is not None and ly0.s % 8 == 0:
        t['cx'], t['l1c'] = PAIRSL1_(ly0, POS, CUM, t['cenD'])
        t['yx'], t['l1y'] = PAIRSL1_(ly0, POS, CUM, [m for row in t['Ym'] for m in row])
    if 'cx' not in t:
        t['cx'] = [int(v) for v in V2.enc_pairs_gated(ly0, POS, CUM, t['cenD'])]
        t['yx'] = [int(v) for v in V2.enc_pairs_gated(ly0, POS, CUM, [m for row in t['Ym'] for m in row])]

def sysc(k, ly):
    if k not in SYSC:
        SYSC[k] = G2.System(ly.ONE, 5, lambda Bd, q=(tuple(k[z:z + 2] for z in range(0, len(k), 2)) if k != 'H' else ()): P.rows_a(Bd, q))
    return SYSC[k]

def uentry(i, c, tubes):

    d = dict(C={str(t['label']): [hx(t['cx']), [str(int(r)) for r in t['rad']], fl3(t['key'])] for t in tubes},
             W={str(t['label']): [hx(t['cx']), [str(int(r)) for r in t['rad']], fl3(t['key'])] for t in c['sings']},
             Q={'%d_%d' % (q['i'], q['k']): [hx(encp(q['cen'])), [str(int(r)) for r in q['rad']], [p in q['chart'] for p in ('12', '13', '23')], int(q['sep']), str(int(q['rho']))] for q in c['pairs']},
             **(dict(G={'_'.join(str(v) for v in q['labels']): [hx(encp(q['cen'])), [str(int(r)) for r in q['rad']], [p in q['chart'] for p in ('12', '13', '23')], int(q['sep']), str(int(q['rho'])), [str(int(v)) for v in q['tau']]] for q in c['groups']}) if c.get('groups') else {}))
    return '%s: %s' % (json.dumps(str(i)), json.dumps(d))

# ------------------------------------------------------------------ pass 1: one cell
def prep(k):
    i, cz, tz, notes, _ = RES[k]
    if cz is None:
        return k, None
    c, tubes = un(cz), list(un(tz) or []) if tz else []
    if not isgood(c, tubes):
        return k, None
    rt, new = dict(asked=0, new=0, leaves=0, old_cost=0.0, new_cost=0.0), {}
    if a.retree:
        for z, t in enumerate(c['sings']):
            if t.get('sharp') and t['sing']['kd'] in (7, 8):
                rt['asked'] += 1
                rt['old_cost'] += TP.cost(t['sing'])
                s_ = TP.best(ENV_, c, tuple(p_ for p_ in ('12', '13', '23') if p_ in [t['key'][y:y + 2] for y in range(0, len(t['key']), 2)]), t, a.leaf2, rt)
                if s_ is not None:
                    t['sing'] = new[z] = s_
                    rt['new'] += 1
                    rt['leaves'] += s_['leaves']
                rt['new_cost'] += TP.cost(t['sing'])
    nz = []
    for t in c['sings']:
        pk_ = [t['key'][z:z + 2] for z in range(0, len(t['key']), 2)]
        for q_ in [0, 1] + [k_ for k_, p_ in ((2, '12'), (3, '13'), (4, '23')) if p_ in pk_]:
            if not KL.lo_ok(c['ly'], R.cm_adde(R.cm_mk(c['ly'], *t['cenD'][q_])[0], t['rad'][q_]), 1):
                nz.append((i, t['label'], q_, bool(t.get('sharp'))))
    fg = bool(any(q.get('kd', 0) >= 5 for q in c['pairs']) or c.get('dh', 10) != 10 or c.get('groups') or any(t.get('sing', {}).get('kd') in (8, 9, 10) for t in c['sings']))
    kd10 = {t['label'] for t in c['sings'] if t.get('sing', {}).get('kd') == 10}
    d = ph(c)
    U = []
    if not nz:
        for t in tubes + list(c['sings']):
            sg = 'sing' in t
            cn = ('W%d' if sg else 'C%d') % t['label']
            cxy(t)
            lt = len(t['cx']) == 10 and len(t['yx']) == 50 and len(t['rad']) == 5 and fits(t['cx'], 84) and fits(t['yx'], 35 if t.get('sharp') else 20)
            if '%d:%s' % (i, cn) in OLDC or (t.get('sharp') and d != 10):
                lt = False
            if lt and 'l1c' in t:
                if max(t['l1c']) > (1 << 60):
                    b_ = TF_.quick_wmax(sysc(t['key'], c['ly']), c, t)
                    lt = (b_ is not None and b_ < 1 << 143) or wmax(c, t) < 1 << 143
            elif lt and max(V2_l1(q) for q in t['cenD']) > (1 << 60):
                lt = wmax(c, t) < 1 << 143
            U.append((cn, t['key'], bool(lt), bool(t.get('sharp')), sg))
    tile = dict(node=i, par=NODES[i]['par'], m1c=NODES[i]['cell'][0], m2c=NODES[i]['cell'][1], hq=NODES[i]['cell'][2], Tc=c['Tcq'], dT=c['dTq'],
                u=RO[i]['I'][:2], g1=RO[i]['I'][2:4], g2=RO[i]['I'][4:6], gT=RO[i]['I'][6:8], R=c['Rq'], sep=round(c['sep'], 6), classes=[t['label'] for t in tubes],
                kills=['u%d' % t['kd'][0] if t['kd'] is not None else t['kx'][0] for t in tubes], levels=[t['level'] for t in tubes], nosep=c['nosep'], a_err=c['a_err'],
                pairs=[dict(i=q['i'], k=q['k'], chart=''.join(q['chart']), sep=q['sep'], kd=q['kd'], ratio=q.get('ratio'), maxB=q['maxB'], level=q['level']) for q in c['pairs']],
                groups=[dict(labels=q['labels'], chart=''.join(q['chart']), sep=q['sep'], k=q['k'], nrm=bool(q.get('nrm')), **({'lam': True} if q.get('lam') else {})) for q in c.get('groups', [])], sings=[t['label'] for t in c['sings']],
                sharp=[t['label'] for t in c['sings'] if t.get('sharp')], sharp_pairs=[[q['i'], q['k']] for q in c['pairs'] if q.get('sharp')], hpins=True)
    return k, dict(uz=uentry(i, c, tubes) if not nz else '', new=new, rt=rt, nz=nz, g=fg, kd10=kd10, dh=d, U=U, nt=len(tubes), P=[(q['i'], q['k'], bool(q.get('sharp')), q['kd']) for q in c['pairs']], G=[(gname(q), 2 if q.get('lam') else bool(q.get('nrm'))) for q in c.get('groups', [])],
                   ks=[(bool(t.get('sharp')), t['sing']['kd']) for t in c['sings']], nosep=len(c['nosep']), tile=tile)

def prepc(ks):
    r, o = [], []
    for k in ks:
        q = prep(k)
        if q[1]:
            o.append(q[1].pop('uz'))
        r.append(q)
    return r, gzip.compress(', '.join(o).encode(), 6) if o else b''

SUM, UZ_ = {}, []
if RES:
    NP1_ = max(1, int(os.environ.get('TWP1') or NPROC))
    with cf.ProcessPoolExecutor(NP1_, mp_context=mp.get_context('fork')) as ex_:
        n_ = max(1, min(32, len(RES) // (8 * NP1_) + 1))
        for r_, z_ in ex_.map(prepc, [range(k_, min(k_ + n_, len(RES))) for k_ in range(0, len(RES), n_)]):
            SUM.update(r_)
            if z_:
                UZ_.append(z_)
good = [k for k in range(len(RES)) if SUM[k]]
RT_ = {}
for k in good:
    for n_, v_ in SUM[k]['rt'].items():
        RT_[n_] = RT_.get(n_, 0) + v_
if a.retree:
    say('RETREE %s' % {k_: round(v_, 1) for k_, v_ in RT_.items()})
NZB = [v for k in good for v in SUM[k]['nz']]
if NZB:
    print('PLAN_BAD nz %d classes: %s' % (len(NZB), NZB[:6]), flush=True)
    sys.exit(8)

# ------------------------------------------------------------------ the modules, divided as in m25
idof = {k: RES[k][0] for k in good}
FORMG = any(SUM[k]['g'] for k in good)
KD10 = {idof[k]: SUM[k]['kd10'] for k in good}
FORM6 = any(KD10.values())
HAS14 = any(SUM[k]['dh'] == 14 for k in good)
OPENH = ['open PTMGb1 PTMF3Leaf MmDisc1.PD%s' % (' MmMid2.PD' if HAS14 else ''), '', 'noncomputable section', '']
JOBS, pmod, hmod, xmod, vmod, lmod, pcls, pcls3, gcls, gnrm, scls, scls3 = [], {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}
XS = [good] if len(good) <= XMIN else [good[k:k + XCELLS] for k in range(0, len(good), XCELLS)]
for n_, L_ in enumerate(XS):
    nm = 'MMU_%s_X%d' % (tag, n_)
    JOBS.append((nm, 'X', L_))
    xmod.update({idof[k]: nm for k in L_})
for z_ in range(0, len(good), a.cells):
    nm = 'MMU_%s_P%d' % (tag, z_ // a.cells)
    JOBS.append((nm, 'P', good[z_:z_ + a.cells]))
    pmod.update({idof[k]: nm for k in good[z_:z_ + a.cells]})
for z_ in range(0, len(good), a.hbatch):
    nm = 'MMU_%s_H%d' % (tag, z_ // a.hbatch)
    JOBS.append((nm, 'H', good[z_:z_ + a.hbatch]))
    hmod.update({idof[k]: nm for k in good[z_:z_ + a.hbatch]})
ALLU = [(k, z) for k in good for z in range(len(SUM[k]['U']))]
batch, wt, nold, nv = [], 0.0, 0, 0

def flush():
    global batch, wt, nv
    if batch:
        nm = 'MMU_%s_V%d' % (tag, nv)
        nv += 1
        JOBS.append((nm, 'V', batch))
        vmod.update({(idof[k], SUM[k]['U'][z][0]): nm for k, z in batch})
        batch, wt = [], 0.0

for k, z in ALLU:
    u = SUM[k]['U'][z]
    if not u[2]:
        nold += 1
        continue
    w = 0.64 if u[3] else 0.2
    if wt + w > a.vw:
        flush()
    batch.append((k, z))
    wt += w
flush()
npm = 0
allp = [(k, z) for k in good for z, q in enumerate(SUM[k]['P']) if not q[2]]
allp3 = [(k, z) for k in good for z, q in enumerate(SUM[k]['P']) if q[2]]
for y_ in range(0, len(allp), a.pbatch):
    nm = 'MMU_%s_Q%d' % (tag, y_ // a.pbatch)
    npm += 1
    JOBS.append((nm, 'Q', allp[y_:y_ + a.pbatch]))
    for k, z in allp[y_:y_ + a.pbatch]:
        pcls.setdefault(idof[k], []).append(('Q%d_%d' % SUM[k]['P'][z][:2], nm))
allg = [(k, z) for k in good for z in range(len(SUM[k]['G']))]
for y_, (k, z) in enumerate(allg):
    nm = 'MMU_%s_W%d' % (tag, y_)
    JOBS.append((nm, 'W', (k, z)))
    gcls.setdefault(idof[k], []).append((SUM[k]['G'][z][0], nm))
    if SUM[k]['G'][z][1] == 2:
        GLX.setdefault(idof[k], set()).add(SUM[k]['G'][z][0])
    gnrm[idof[k]] = 'GrpOKX' if idof[k] in GLX else 'GrpOKN' if SUM[k]['G'][z][1] else 'GrpOKG'
for y_ in range(0, len(allp3), a.p3batch):
    nm = 'MMU_%s_Q%d' % (tag, npm)
    npm += 1
    JOBS.append((nm, 'Q3', allp3[y_:y_ + a.p3batch]))
    for k, z in allp3[y_:y_ + a.p3batch]:
        if SUM[k]['P'][z][3] in (5, 6, 7, 8):
            (SPS if SUM[k]['P'][z][3] == 8 else SPM if SUM[k]['P'][z][3] == 7 else SPL).setdefault(idof[k], set()).add('Q%d_%d' % SUM[k]['P'][z][:2])
        pcls3.setdefault(idof[k], []).append(('Q%d_%d' % SUM[k]['P'][z][:2], nm))
for y_ in range(0, len(ALLU), a.sw):
    nm = 'MMU_%s_S%d' % (tag, y_ // a.sw)
    JOBS.append((nm, 'S', ALLU[y_:y_ + a.sw]))
    for k, z in ALLU[y_:y_ + a.sw]:
        u = SUM[k]['U'][z]
        lmod.setdefault(idof[k], set()).add(nm)
        if u[4]:
            (scls3 if u[3] else scls).setdefault(idof[k], []).append((u[0], nm))
cur, cnt, nt_ = [], 0, 0
for k in good + [None]:
    if k is None or (cur and (cnt + SUM[k]['nt'] > a.tcls or len(cur) >= a.tcells)):
        if cur:
            JOBS.append(('MMU_%s_T%d' % (tag, nt_), 'T', cur))
            nt_ += 1
        cur, cnt = [], 0
    if k is not None:
        cur.append(k)
        cnt += SUM[k]['nt']
xi = lambda ids: ['import ' + m for m in sorted(set(xmod[i] for i in ids), key=lambda s: int(s.rsplit('_X', 1)[1]))]
say('DIVIDED %d cells, %d class units, %d modules (X %d)' % (len(good), len(ALLU), len(JOBS), len(XS)))

# ------------------------------------------------------------------ pass 2: one module
CC_, CW_ = {}, [0]

def cellof(k):
    if k in CC_:
        v = CC_[k] = CC_.pop(k)
        return v
    v = cellof_(k)
    w = 1 + len(SUM[k]['U'])
    while CC_ and CW_[0] + w > CCU_:
        j = next(iter(CC_))
        del CC_[j]
        CW_[0] -= 1 + len(SUM[j]['U'])
    CC_[k] = v
    CW_[0] += w
    return v

def cellof_(k):
    i, cz, tz, notes, _ = RES[k]
    c, tubes = un(cz), list(un(tz) or []) if tz else []
    S = SUM[k]
    for z, s in S['new'].items():
        c['sings'][z]['sing'] = s
    d = ph(c)
    for t, u in zip(tubes + list(c['sings']), S['U']):
        assert (u[0] == ('W%d' if 'sing' in t else 'C%d') % t['label']) and u[1] == t['key']
        t['cn'], t['light'] = u[0], u[2]
    c['_rec'] = V2.enc_cms_gated(ly0, POS, CUM, c['PINS'])
    c['PINX'] = [int(v) for v in c['_rec'][:20]]
    c['PAl'] = (nat(c['_rec'][14]), nat(c['_rec'][15]))
    lh0, POH, CUH = PH_[d]
    c['_rech'] = V2.enc_cms_gated(lh0, POH, CUH, [tuple(v) for v in c['H']['PINSH']] + [tuple(c['H']['r']['PZ'])])
    c['PINXH'] = [int(v) for v in c['_rech'][:20]]
    return i, c, tubes

def unit(k, z):
    i, c, tubes = cellof(k)
    t = tubes[z] if z < len(tubes) else c['sings'][z - len(tubes)]
    return i, c, t

def mod_P(ks):
    L = ['import PTMF3Leaf_Pack6_v2\nimport MmDisc1.UnpV1', ''] + HEAD + ['/-! Pins of degree 6 of root-following tiles (mmDisc1 mmd_planwrite_v2 %s): F3 box %s, root %d, tree nodes %s. -/' % (SHA, TREE['box'], TREE['j'], ' '.join(str(idof[k]) for k in ks)), '']
    for k in ks:
        i, c, tubes = cellof(k)
        L += ['namespace MMU.%s.n%d' % (tag, i), ''] + OPEN
        rec = c['_rec']
        for q, n_ in enumerate(('PM1', 'PM2', 'PM3', 'PA', 'PB')):
            re_, im_, Lm, em = rec[4 * q:4 * q + 4]
            if n_ == 'PA':
                L += ['noncomputable def XR : Nat := %s' % PK.lean_nat(re_), 'noncomputable def XI : Nat := %s' % PK.lean_nat(im_),
                      'noncomputable def PA : PTM.CM := ⟨PTM.Pack.comp LAY6.s POS6 XR, PTM.Pack.comp LAY6.s POS6 XI, %s, %s⟩' % (nat(Lm), nat(em))]
            else:
                L.append('noncomputable def %s : PTM.CM := ⟨PTM.Pack.comp LAY6.s POS6 %s, PTM.Pack.comp LAY6.s POS6 %s, %s, %s⟩' % (n_, PK.lean_nat(re_), PK.lean_nat(im_), nat(Lm), nat(em)))
        L.append(pairs_def('SB', [c['SB']]))
        L += ['', 'end', '', 'end MMU.%s.n%d' % (tag, i), '']
    return L

def mod_X(ks):
    L = ['import PTMQ.WFastV2' + ('\nimport MmDisc1.UnpV1' if a.vunp else ''), ''] + HEAD + ['/-! Packed pins (re, im, L, e of M1, M2, M3, a, b) in degree 6 and 10 (mmDisc1 mmd_planwrite_v10 %s): F3 box %s, root %d. -/' % (SHA, TREE['box'], TREE['j']), '']
    for k in ks:
        i, c, _ = cellof(k)
        L += ['namespace MMU.%s.n%d' % (tag, i), 'noncomputable section', 'noncomputable def PINX : List Nat := %s' % V2.nats(c['PINX']), 'noncomputable def PINXH : List Nat := %s' % V2.nats(c['PINXH']), 'end', 'end MMU.%s.n%d' % (tag, i), '']
    return L

def mod_H(ks):
    tb = [(idof[k], k) for k in ks]
    L = ['import MmDisc1.PairLeafV3\nimport MmDisc1.UnpV1' + ('\nimport MmMid2.KillPV1' if FORMG else '') + ('\nimport MmMid2.Hi14V1' if HAS14 else '') + ('\nimport PTMQ.WDenseV2\n' + '\n'.join(xi([i for i, _ in tb]))), ''] + HEAD + ['/-! Pins and root tube of degree 10 of the cells (mmDisc1 mmd_planwrite_v2 %s): F3 box %s, root %d, tree nodes %s. -/' % (
        SHA, TREE['box'], TREE['j'], ' '.join(str(i) for i, _ in tb)), '']
    for i, k_ in tb:
        c = cellof(k_)[1]
        h, r8 = c['H'], c['H']['r']
        m1q, m2q, hq, T0q, T1q = NODES[i]['cell']
        r = RO[i]
        L += ['namespace MMU.%s.n%d' % (tag, i), ''] + OPENH
        dh_ = c['dh']
        lh0, POH, CUH = PH_[dh_]
        LH_, PO_, P6_, DF_, HI_, NS_ = LNM[dh_]
        rec = V2.enc_cms_gated(lh0, POH, CUH, [tuple(v) for v in h['PINSH']] + [tuple(r8['PZ'])])
        c['PINXH'] = [int(v) for v in rec[:20]]
        assert all(((c['PINX'][4 * q + z] >> 16) & 1023) <= 4 and ((c['PINXH'][4 * q + z] >> 16) & 1023) <= 4 for q in range(3) for z in (0, 1)), 'mass pins'
        for q, n_ in enumerate(('HM1', 'HM2', 'HM3', 'HPA', 'HPB', 'HPZ')):
            re_, im_, Lm, em = rec[4 * q:4 * q + 4]
            L.append('noncomputable def %s : PTM.CM := ⟨PTM.Pack.comp %s.s %s %s, PTM.Pack.comp %s.s %s %s, %s, %s⟩' % (n_, LH_, PO_, PK.lean_nat(re_), LH_, PO_, PK.lean_nat(im_), nat(Lm), nat(em)))
        L += [pairsh('HSZ', [r8['SZ']], dh_), pairsh('HSB', [h['SB']], dh_), pairsh('HC', [r8['uD']], dh_), 'noncomputable def HR : List Nat := [%s]' % nat(r8['rad']),
              'noncomputable def HY : List (List (Int × Int)) := PTM.Pack.rows %s.s %s 1 1 %s' % (LH_, PO_, NL(V2.enc_pairs_gated(lh0, POH, CUH, [r8['YD']]))),
              'noncomputable def PINSH : List PTM.CM := [HM1, HM2, HM3, HPA, HPB]', '',
              'noncomputable def BOXH : D3PTM.NP2.NPBox where', '  ly0 := %s' % LH_, '  ly1 := %s' % LH_, '  m1c := %d' % m1q, '  m2c := %d' % m2q, '  hq := %d' % hq, '  acr := 0', '  aci := 0', '  raq := 1',
              '  P0 := PINSH', '  P1 := PINSH', '  sb0 := HSB', '  sb1 := HSB', '  tubes := []', '  oreg := []', '  drops := []', '',
              'noncomputable def TILEH : MmDisc1.B1.TileU where', '  Tc := %d' % c['Tcq'], '  dT := %d' % c['dTq'], '  SZ := HSZ', '  PZ := HPZ', '  cU := HC', '  rU := HR', '  YU := HY',
              '  r := ⟨%s, %d⟩' % (', '.join('(%d)' % v for v in r['I']), c['Rq']), '  thq := %d' % c['thq'], '  kl := %s' % nat(c['kl']), '  tlq := %d' % c['tlq'], '  kh := %s' % nat(c['kh']), '  X := []', '',
              '/-- pins and root tube of degree 10 over the cell, inside the rough tube of the tile -/', 'theorem TILEH_ok : MmDisc1.B1.TileUOK D3PTM.NP2.CTF3 BOXH TILEH where',
              '  tubes := { DF0 := ' + DF_ + ', DF1 := ' + DF_ + ', sc0 := by decide +kernel, sc1 := by decide +kernel, grp := by decide +kernel, clen := by decide +kernel,',
              '             tube := fun i hi => absurd hi (Nat.not_lt_zero i), nz := fun i hi => absurd hi (Nat.not_lt_zero i), kill := fun i hi => absurd hi (Nat.not_lt_zero i),',
              '             reg := fun i hi => absurd hi (Nat.not_lt_zero i), sep := by decide +kernel }',
              '  pins := { ly := rfl, P := rfl, len := rfl, %s }' % ', '.join('%s := by decide +kernel' % f for f in ('pm1', 'pm2', 'pm3', 'zok', 'pz', 'uok', 'pa', 'sbok', 'pbev', 'pb')),
              '  loc := { len := by decide +kernel, tube := by decide +kernel, small := by decide +kernel, inside := by decide +kernel }',
              '  hq := by decide', '  dT := by decide', '  kl := by decide +kernel', '  kh := %s' % ('Or.inl rfl' if c['kh'] == 0 else 'Or.inr (by decide +kernel)'),
              '  X := fun i hi => absurd hi (Nat.not_lt_zero i)', ''] + (['/-- the packed pins of the light checks are polynomials of both layouts -/', 'theorem PINX_ok : PTMQ.pinChk PTMQ.E6 PTMQ.E6P 126 5 PINX = true := by decide +kernel',
              'theorem PINXH_ok : PTMQ.pinChk PTMQ.E10 PTMQ.E10P 126 5 PINXH = true := by decide +kernel' if dh_ == 10 else '', ''] if a.closed else []) + (['theorem HI : MmMid2.Hi %s %s := %s' % (LH_, P6_, HI_), ''] if FORMG else []) + ['end', '', 'end MMU.%s.n%d' % (tag, i), '']
    L += ['#print axioms MMU.%s.n%d.TILEH_ok' % (tag, i) for i, _ in tb] + ['']
    return L

def mod_V(us):
    L = ['\n'.join(xi([idof[k] for k, _ in us])), ''] + HEAD + ['/-! Data and closed tube checks (PTMQ) of class tubes, F3 box %s, root %d: %s. -/' % (TREE['box'], TREE['j'], ', '.join('n%d %s' % (idof[k], SUM[k]['U'][z][0]) for k, z in us)), '']
    cur = None
    for k, z in us:
        i, c, t = unit(k, z)
        cxy(t)
        if i != cur:
            if cur is not None:
                L += ['end', 'end MMU.%s.n%d' % (tag, cur), '']
            L += ['namespace MMU.%s.n%d' % (tag, i), 'noncomputable section', '']
            cur = i
        cn = t['cn']
        L += ['noncomputable def %s_cx : List Nat := %s' % (cn, nats_v(t['cx'])), 'noncomputable def %s_yx : List Nat := %s' % (cn, nats_v(t['yx'])), 'noncomputable def %s_rad : List Nat := [%s]' % (cn, ', '.join(nat(r) for r in t['rad'])),
              'theorem %s_c : PTMQ.%s %s %s_cx %s_yx %s_rad PINX%s = true := by decide +kernel' % (cn, 'wchkS' if t.get('sharp') else 'wchkL', CHF[t['key']], cn, cn, cn, ' PINXH' if t.get('sharp') else ''), '']
    return L + ['end', 'end MMU.%s.n%d' % (tag, cur), '']

def mod_Q(x):
    tb = [(idof[k], cellof(k)[1], cellof(k)[1]['pairs'][z]) for k, z in x]
    L = ['\n'.join('import %s' % m for m in ['MmDisc1.PairLeafV1', 'MmDisc1.UnpV1'] + sorted(set(pmod[i] for i, _, _ in tb))), ''] + HEAD + [
        '/-! Pair tubes of root-following tiles, F3 box %s, root %d: %s. -/' % (TREE['box'], TREE['j'], ', '.join('n%d %d-%d' % (i, q['i'], q['k']) for i, _, q in tb)), '']
    for i, c, q in tb:
        L += ['namespace MMU.%s.n%d' % (tag, i), ''] + OPEN
        T, cn, kt = pair_text(q)
        L += T + ['theorem %s_ok : MmDisc1.B1.PairOK LAY6 %s %s %s %s where' % (cn, PLIST, nat(c['kl']), nat(c['kh']), cn), '  s5 := by decide', '  cl := by decide +kernel', '  rl := by decide +kernel',
                  '  tube := by decide +kernel', '  rho := by decide +kernel', '  nz := by decide +kernel', '  sl := by decide +kernel', '  kill := %s' % kt, '', 'end', '', 'end MMU.%s.n%d' % (tag, i), '']
    L += ['#print axioms MMU.%s.n%d.Q%d_%d_ok' % (tag, i, q['i'], q['k']) for i, _, q in tb] + ['']
    return L

def mod_W(x):
    k_, z = x
    i, c, _ = cellof(k_)
    q = c['groups'][z]
    cn, n5 = gname(q), 5 * q['k']
    fl = ', '.join('true' if p in q['chart'] else 'false' for p in ('12', '13', '23'))
    LH_, P6_ = LNM[c['dh']][0], LNM[c['dh']][2]
    return ['\n'.join('import %s' % m for m in (['MmMid2.GrpMuG1'] if q.get('lam') else []) + ['MmGrp.GrpNrmV1' if q.get('nrm') else 'MmGrp.GrpBlkV1', hmod[i], pmod[i]]), ''] + HEAD + [
        '/-! %d classes in one tube, F3 box %s, root %d: n%d %s. -/' % (q['k'], TREE['box'], TREE['j'], i, cn), '', 'namespace MMU.%s.n%d' % (tag, i), ''] + OPENH + [
        'noncomputable def %s_cx : List Nat := %s' % (cn, NL(V2.enc_pairs_gated(ly0, POS, CUM, q['cen']))), 'noncomputable def %s_yx : List Nat := %s' % (cn, NL(V2.enc_pairs_gated(ly0, POS, CUM, [m for row in q['Y'] for m in row]))),
        'noncomputable def %s_rad : List Nat := [%s]' % (cn, ', '.join(nat(r) for r in q['rad'])), '', *(['/-- a polynomial next to the inverse of the norm of A1 -/', 'noncomputable def %s_h : Int × Int := (PTM.Pack.pairs LAY6.s POS6 1 %s).getD 0 (0, 0)' % (cn, NL(V2.enc_pairs_gated(ly0, POS, CUM, [tuple(q['lamh'])]))), ''] if q.get('lam') else []),
        '/-- the classes %s in one tube, separating coordinate %d shifted by a constant -/' % (', '.join(str(v) for v in q['labels']), q['sep']),
        'noncomputable def %s : MmGrp.GrpT := ⟨⟨%s⟩, %d, %d, (%d, %d), %s_cx, %s_yx, %s_rad, %s, %s⟩' % (cn, fl, q['sep'], q['k'], q['tau'][0], q['tau'][1], cn, cn, cn, nat(int(q['rho'])), ltree(q['tree'])), '',
        'theorem %s_ok : MmGrp.%s %s %s %s PINSH %d %d %s where' % (cn, 'GrpOKX' if q.get('lam') else 'GrpOKN' if q.get('nrm') else 'GrpOKG', LH_, P6_, PLIST, c['Tcq'], c['dTq'], cn), '  k23 := by decide', '  s5 := by decide', '  fc := by decide +kernel', '  fy := by decide +kernel', '  cl := by decide +kernel', '  rl := by decide +kernel',
        '  tube := by decide +kernel', '  root := by decide +kernel', '  nz := by decide +kernel', '  sl := by decide +kernel', '  ev := by decide +kernel', '  kill := Or.inr ⟨%s_h, [%s], [%s], by decide +kernel⟩' % ((cn,) + tuple(', '.join('(%d)' % v if v < 0 else '%d' % v for v in l_) for l_ in q['lam'])) if q.get('lam') else '  kill := by decide +kernel', '', 'end', '', 'end MMU.%s.n%d' % (tag, i), '',
        '#print axioms MMU.%s.n%d.%s_ok' % (tag, i, cn), '']

def mod_Q3(x):
    tb = [(idof[k], cellof(k)[1], cellof(k)[1]['pairs'][z]) for k, z in x]
    L = ['\n'.join('import %s' % m for m in (['MmMid2.PairSplitG1'] if any(q['kd'] in (5, 6) for _, _, q in tb) else []) + (['MmMid2.PairSplitG2'] if any(q['kd'] == 7 for _, _, q in tb) else []) + (['MmMid2.PairCrossG1'] if any(q['kd'] == 8 for _, _, q in tb) else []) + sorted(set(hmod[i] for i, _, _ in tb)) + sorted(set(pmod[i] for i, _, _ in tb))), ''] + HEAD + [
        '/-! Pair tubes with a sharp residual, F3 box %s, root %d: %s. -/' % (TREE['box'], TREE['j'], ', '.join('n%d %d-%d' % (i, q['i'], q['k']) for i, _, q in tb)), '']
    for i, c, q in tb:
        cn = 'Q%d_%d' % (q['i'], q['k'])
        fl = ', '.join('true' if p in q['chart'] else 'false' for p in ('12', '13', '23'))
        kt = 'Or.inr ⟨%d, %d, by decide +kernel⟩' % (q['l'], q['lm']) if q['kd'] == 8 else 'Or.inr ⟨%s, %s, %s, by decide +kernel⟩' % (znum(q['mu'][0]), znum(q['mu'][1]), nat(q['l'])) if q['kd'] == 7 else 'Or.inr (Or.inr (Or.inl ⟨%s_sp, by decide +kernel⟩))' % cn if q['kd'] == 5 else 'Or.inr (Or.inr (Or.inr (by decide +kernel)))' if q['kd'] == 6 else 'Or.inr ⟨rfl, by decide, by decide, by decide +kernel⟩' if q['kd'] == 4 else 'Or.inl (%s)' % ['Or.inl (Or.inl ⟨rfl, by decide +kernel⟩)', 'Or.inl (Or.inr (Or.inl ⟨rfl, by decide, by decide +kernel⟩))', 'Or.inl (Or.inr (Or.inr ⟨rfl, by decide, by decide, by decide +kernel⟩))', 'Or.inr ⟨rfl, by decide +kernel⟩'][q['kd']]
        assert FORMG or q['kd'] < 5, 'kinds 5 to 8 only in the form PairOKG6 / PairOKG7 / PairOKG8'
        L += ['namespace MMU.%s.n%d' % (tag, i), ''] + OPENH + [
            'noncomputable def %s_cx : List Nat := %s' % (cn, NL(V2.enc_pairs_gated(ly0, POS, CUM, q['cen']))), 'noncomputable def %s_yx : List Nat := %s' % (cn, NL(V2.enc_pairs_gated(ly0, POS, CUM, [m for row in q['Y'] for m in row]))),
            'noncomputable def %s_cen : List (Int × Int) := PTM.Pack.pairs LAY6.s POS6 10 %s_cx' % (cn, cn), 'noncomputable def %s_rad : List Nat := [%s]' % (cn, ', '.join(nat(r) for r in q['rad'])),
            'noncomputable def %s_Y : List (List (Int × Int)) := PTM.Pack.rows LAY6.s POS6 10 10 %s_yx' % (cn, cn), '', '/-- classes %d and %d in one tube, separating coordinate %d, sharp residual -/' % (q['i'], q['k'], q['sep']),
            'noncomputable def %s : MmDisc1.B1.PairT := ⟨⟨%s⟩, %d, %s_cen, %s_rad, %s_Y, %s, [%s], %d, %s, %s⟩' % (cn, fl, q['sep'], cn, cn, cn, nat(q['rho']), ', '.join(nat(v) for v in q['nl']), q['kd'], nat(q['l']), nat(q['lm'])), '',
            *(['/-- the polynomial square root of the discriminant and the kills of the two members -/', 'noncomputable def %s_sp : MmDisc1.PD.SplitD := ⟨(PTM.Pack.pairs LAY6.s POS6 1 %s).getD 0 (0, 0), %s, %s, %d, %s, %s, %d, %s, %s⟩' % (
                cn, NL(V2.enc_pairs_gated(ly0, POS, CUM, [tuple(q['split']['dl'])])), nat(q['split']['ld']), nat(q['split']['ep']), q['split']['p'][0], nat(q['split']['p'][1]), nat(q['split']['p'][2]), q['split']['m'][0], nat(q['split']['m'][1]), nat(q['split']['m'][2])), ''] if q['kd'] == 5 else []),
            ('theorem %s_ok : MmMid2.PairOKG%s %s %s %s PINSH %s %s %s %s_cx %s_yx where' % (cn, '8' if q['kd'] == 8 else '7' if q['kd'] == 7 else '6' if q['kd'] in (5, 6) else '', LNM[c['dh']][0], LNM[c['dh']][2], PLIST, nat(c['kl']), nat(c['kh']), cn, cn, cn) if FORMG else
             'theorem %s_ok : MmDisc1.B1.PairOK5 %s PINSH %s %s %s %s_cx %s_yx where' % (cn, PLIST, nat(c['kl']), nat(c['kh']), cn, cn, cn)), '  cen := rfl', '  Y := rfl', '  fc := by decide +kernel', '  fy := by decide +kernel',
            '  core := { s5 := by decide, cl := by decide +kernel, rl := by decide +kernel, rho := by decide +kernel, nz := by decide +kernel, sl := by decide +kernel }', '  tube := by decide +kernel', '  kill := %s' % kt, '', 'end', '', 'end MMU.%s.n%d' % (tag, i), '']
    L += ['#print axioms MMU.%s.n%d.Q%d_%d_ok' % (tag, i, q['i'], q['k']) for i, _, q in tb] + ['']
    return L

def mod_S(us):
    keys = sorted(set(SUM[k]['U'][z][1] for k, z in us))
    ids = [idof[k] for k, _ in us]
    im = (['MmMid2.KillHV1' if FORM6 else 'MmMid2.KillPV1', 'MmMid2.TreeV1'] if FORMG else []) + (['MmMid2.Hi14V1'] if HAS14 else []) + ['MmDisc1.SharpLeafV3', 'MmDisc1.SingLeafV2', 'PTMQ.WDenseV2'] + ['PTMF3Leaf_Chart%s_v1' % q for q in keys] + ['PTMDotF_v1', 'PTMKillCx_v1', 'MmDisc1.KillDefsV1', 'MmDisc1.UnpV1'] + sorted(set(pmod[i] for i in ids)) + sorted(set(hmod[i] for i in ids)) + sorted(set(vmod[idof[k], SUM[k]['U'][z][0]] for k, z in us if SUM[k]['U'][z][2]), key=lambda s: int(s.rsplit('_V', 1)[1]))
    L = ['\n'.join('import %s' % m for m in im), ''] + HEAD + ['/-! Class tubes of root-following tiles, F3 box %s, root %d: %s. -/' % (TREE['box'], TREE['j'], ', '.join('n%d %s (%s)' % (idof[k], SUM[k]['U'][z][0], SUM[k]['U'][z][1]) for k, z in us)), '']
    cur = None
    for k, z in us:
        i, c, t = unit(k, z)
        if not t['light']:
            cxy(t)
        if i != cur:
            if cur is not None:
                L += ['end', '', 'end MMU.%s.n%d' % (tag, cur), '']
            L += ['namespace MMU.%s.n%d' % (tag, i), ''] + OPENH
            cur = i
        L += sing_text(i, c, t) if 'sing' in t else leaf_text(i, c, t)
    return L + ['end', '', 'end MMU.%s.n%d' % (tag, cur), '']

def mod_T(ks):
    ids = [idof[k] for k in ks]
    L = ['\n'.join('import %s' % m for m in (['MmMid2.KillHV1' if FORM6 else 'MmMid2.KillPV1'] if FORMG else []) + (['MmMid2.Hi14V1'] if HAS14 else []) + ['MmDisc1.TileAuxV2', 'MmDisc1.TileSV1'] + sorted(set(m for i in ids for _, m in gcls.get(i, ()))) + sorted(set(q for i in ids for q in lmod.get(i, ())), key=lambda s: int(s.rsplit('_S', 1)[1])) + sorted(set(pmod[i] for i in ids)) + sorted(set(hmod[i] for i in ids)) + sorted(set(m for i in ids for _, m in pcls.get(i, ())), key=lambda s: int(s.rsplit('_Q', 1)[1])) + sorted(set(m for d_ in (pcls3, scls3) for i in ids for _, m in d_.get(i, ()) if '_S' not in m))), ''] + HEAD + [
        '/-! Root-following tiles (mmDisc1 mmd_planwrite_v2 %s), F3 box %s, root %d: for every node `TILE_ok : MmDisc1.B1.TileSOK ..`, `TB : MmGroup1.TileB` and `TB_ok : TB.OKW`. -/' % (SHA, TREE['box'], TREE['j']), '']
    for k in ks:
        i, c, tubes = cellof(k)
        L += tile_text(i, c, tubes)
    return L + ['#print axioms MMU.%s.n%d.%s' % (tag, i, q) for i in ids for q in ['TB_ok'] + (['SINGS_ok'] if scls.get(i) else []) + (['SINGS3_ok'] if scls3.get(i) else []) + (['PAIRS3_ok'] if pcls3.get(i) else []) + (['GRPS3_ok'] if gcls.get(i) else [])] + ['']

MOD = dict(P=mod_P, X=mod_X, H=mod_H, V=mod_V, Q=mod_Q, W=mod_W, Q3=mod_Q3, S=mod_S, T=mod_T)

def gen(n):
    nm, kind, x = JOBS[n]
    b = '\n'.join(MOD[kind](x)).encode()
    with open(os.path.join(a.outdir, nm + '.lean'), 'wb') as f:
        f.write(b)
    return nm, hashlib.sha256(b).hexdigest()[:16], len(b)

def unitsjson(ks):

    o = []
    for k in ks:
        i, c, tubes = cellof(k)
        d = dict(C={str(t['label']): [hx(encp(t['cenD'])), [str(int(r)) for r in t['rad']], fl3(t['key'])] for t in tubes},
                 W={str(t['label']): [hx(encp(t['cenD'])), [str(int(r)) for r in t['rad']], fl3(t['key'])] for t in c['sings']},
                 Q={'%d_%d' % (q['i'], q['k']): [hx(encp(q['cen'])), [str(int(r)) for r in q['rad']], [p in q['chart'] for p in ('12', '13', '23')], int(q['sep']), str(int(q['rho']))] for q in c['pairs']},
                 **(dict(G={'_'.join(str(v) for v in q['labels']): [hx(encp(q['cen'])), [str(int(r)) for r in q['rad']], [p in q['chart'] for p in ('12', '13', '23')], int(q['sep']), str(int(q['rho'])), [str(int(v)) for v in q['tau']]] for q in c['groups']}) if c.get('groups') else {}))
        o.append('%s: %s' % (json.dumps(str(i)), json.dumps(d)))
    return ', '.join(o)

BS_ = max(32, min(320, len(good) // (3 * NPROC) + 1))
BU_ = max(200, min(int(os.environ.get('TWUNITS', '1200')), len(ALLU) // (3 * NPROC) + 1))
CCU_ = 3 * BU_ // 2
BND_, POSB_, u_ = [0], {}, 0
for n_, k in enumerate(good):
    w_ = 1 + len(SUM[k]['U'])
    if n_ > BND_[-1] and (n_ - BND_[-1] >= BS_ or u_ + w_ > BU_):
        BND_.append(n_)
        u_ = 0
    u_ += w_
    POSB_[k] = len(BND_) - 1
BND_.append(len(good))
BLK_ = [[] for _ in range(len(BND_) - 1)]
for n_, (nm_, kd_, x_) in enumerate(JOBS):
    BLK_[POSB_[x_[0] if isinstance(x_, tuple) else x_[0] if kd_ in 'XPHT' else x_[0][0]]].append(n_)

def gens(b):

    r = [gen(n) for n in sorted(BLK_[b], key=lambda n: ('XHPTSVQW'.index(JOBS[n][1][0]), n))]
    return r, None

os.makedirs(a.outdir, exist_ok=True)
shas, size = {}, {}
order = [j[0] for j in JOBS]
if len(XS) > 1:
    json.dump({str(i): m for i, m in xmod.items()}, open(os.path.join(a.outdir, 'xmod_%s.json' % tag), 'w'))
failed = {r[0]: r[3] for r in RES if r[3]}
ntub = sum(SUM[k]['nt'] for k in good)

def tagjson(shas, tot):
    return dict(format='MMU_TILES_v6' if a.closed else 'MMU_TILES_v5', form='S', units='units_%s.json.gz' % tag, sings_form='SingOK2', old_checks=nold, tb='TB', sharp_unit=('SingOKG6' if FORM6 else 'SingOKG5') if FORMG else 'SingOK6', sharp_block=('MmMid2.KillHV1' if FORM6 else 'MmMid2.KillPV1') if FORMG else 'MmDisc1.SingBlkV6', formg=FORMG, has14=HAS14, tag=tag, box=TREE['box'], boxes=TREE['boxes'], mbox=TREE['mbox'], j=TREE['j'], part=TREE.get('part'), emit=SHA, tree=os.path.basename(a.tree),
            tiles=[SUM[k]['tile'] for k in good], failed=failed, plan_sha=ST['SHAPLAN'], modules=order, sha16={nm: shas[nm] for nm in order}, bytes=tot, classes=ntub, cpu=round(CPU, 1), wall=round(time.time() - t_start, 1))

def wjson(name, write):
    f_ = os.path.join(a.outdir, name)
    write(f_ + '.new')
    os.replace(f_ + '.new', f_)

def wunits(f_):
    with open(f_, 'wb') as f:
        f.write(gzip.compress(('{"format": "MMU_UNITS_v1", "tag": %s, "sings_form": "SingOK2", "nodes": {' % json.dumps(tag)).encode(), 6))
        for n_, z_ in enumerate(UZ_):
            if n_:
                f.write(gzip.compress(b', ', 6))
            f.write(z_)
        f.write(gzip.compress(b'}}', 6))

def wtiles(f_):
    with open(f_, 'w') as f:
        f.write(json.dumps(dict(tagjson({nm: None for nm in order}, 0), units_only=True)))

wjson('units_%s.json.gz' % tag, wunits)
wjson(tag + '.json', wtiles)
UZ_ = []
say('UNITS_READY')
with cf.ProcessPoolExecutor(NPROC, mp_context=mp.get_context('fork')) as ex_:
    for n_, (r_, z_) in enumerate(ex_.map(gens, range(len(BLK_)), chunksize=1)):
        for nm, s, b in r_:
            shas[nm], size[nm] = s, b
    say('WRITTEN %d modules, %d bytes' % (len(shas), sum(size.values())))
    assert len(shas) == len(JOBS)
tot = sum(size.values())
info = tagjson(shas, tot)
json.dump(info, open(os.path.join(a.outdir, tag + '.json'), 'w'))
nf = sum(len(v) for v in failed.values())
print('NOSEP pairs inside one tile: %d in %d tiles' % (sum(SUM[k]['nosep'] for k in good), sum(1 for k in good if SUM[k]['nosep'])))
KS = [v for k in good for v in SUM[k]['ks']]
lv = {}
for k in good:
    for v in SUM[k]['tile']['levels']:
        lv[v] = lv.get(v, 0) + 1
print('SINGS %d in %d cells, kinds %s' % (sum(1 for s, _ in KS if not s), sum(1 for k in good if SUM[k]['ks']), {q: sum(1 for s, d in KS if not s and d == q) for q in range(4)}))
print('SHARP classes %d kinds %s, pairs %d kinds %s, cells with pins of degree 10: %d' % (sum(1 for s, _ in KS if s), {q: sum(1 for s, d in KS if s and d == q) for q in range(11)}, len(allp3), {q: sum(1 for k, z in allp3 if SUM[k]['P'][z][3] == q) for q in range(5)}, len(good)))
print('PAIRS %d in %d cells' % (len(allp), sum(1 for k in good if SUM[k]['P'])))
print('CLOSED checks: %d light modules, %d modules of statements, %d classes with the old check' % (sum('_V' in m for m in order), sum('_S' in m for m in order), nold))
print('MODULES P %d L %d T %d; %d cells, %d classes, failed %d %s; levels %s; %d bytes (%d per class); cpu %.0f s (%.2f per class)' % (sum('_P' in m for m in order), sum('_L' in m for m in order), nt_, len(good), ntub, nf, dict(list(failed.items())[:4]), lv, tot, tot // max(1, ntub), CPU, CPU / max(1, ntub)))
print('%s %s' % ('PLANWRITE_OK' if not unresolved else 'PLANWRITE_OPEN', tag))
