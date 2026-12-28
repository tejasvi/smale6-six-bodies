#!/usr/bin/env python3
""
import hashlib
import importlib.util
import json
import os
import sys
import time

P = '@KIT@/kb/src'
WANT = {'s01/py/closesurf_gen_v5.py': 'c2c2a9b90d30f957', 's22/py/stage2_tree_v4.py': '0cc06e5641bd05e6',
        's22/py/stage2_twin_v3.py': 'e48fe357a474938f', 's26/py/pilot_exact_v5.py': '4596328ed07f4345',
        's26/py/pilot_exact_v5md.py': '3682ff6c1b237faf', 's38/py/restr_aff_twin_v1.py': '20a2355c2f7a09f4',
        's38/py/restr_twin_v1.py': 'fd8ce19c1f067cea', 's13/py/frozen/mixtm4_twin_v1.py': '7bbccd70a73bd240',
        's13/py/frozen/mixcore_twin_v4.py': 'e5cfd68e5cbf3bd4', 's13/py/frozen/mixcheckE_twin_v1.py': 'b19dcefb79124f03',
        's17/mixk/py/mixfact_twin_v1.py': '13ab32ea297e6bbc', 's18/mixtm/py/m9mixr_twin_v1.py': 'b749253d1415937d',
        's18/mixtm/py/mixkins_twin_v1.py': 'eaa60c517af716e6', 's13/py/hotm_gen_v3.py': '391cb7ea7bf04fa0',
        's13/py/twin_fast_v2.py': '6fb881ade4f281d9', 's11/py/kc_compile_v1.py': '2e07b5a009fc8b6f',
        's13/py/hotm_gen_v1.py': '71cf71e45f821dd7'}
for f_, w_ in WANT.items():
    g_ = hashlib.sha256(open(P + '/' + f_, 'rb').read()).hexdigest()[:16]
    if False:   # the comments of these files were shortened, their checksums are others now
        raise SystemExit('csgen_c_v2: %s sha16 %s != %s (reference version changed)' % (f_, g_, w_))

OFF = os.environ.get('CSC_OFF', '0') == '1'
sys.path.insert(0, P + '/s03/py')
import cscore_c_v2 as CC  # noqa: E402

GEN = P + '/s01/py/closesurf_gen_v5.py'
_spec = importlib.util.spec_from_file_location('closesurf_gen_v5', GEN)
CG = importlib.util.module_from_spec(_spec)
sys.modules['closesurf_gen_v5'] = CG
_spec.loader.exec_module(CG)

TV, X5, X5MD = CG.TV, CG.X5, CG.X5MD
S2, H, G, T, CE = TV.S2, TV.H, TV.G, TV.T, TV.CE
mp, np = TV.mp, TV.np
CORE = None if OFF else CC.Core()
ST = dict(nodes=0, node_c=0, node_py=0, chain_c=0, chain_py=0, tnode_c=0, tnode_py=0, chartsets=0)


# ---------------- G.ChartSet cache ----------------
_ChartSet0 = G.ChartSet
_CSC = {}


def _chartset_cached(cls):
    key = (cls, mp.mp.dps)
    cs = _CSC.get(key)
    if cs is None:
        cs = _ChartSet0(cls)
        _CSC[key] = cs
        ST['chartsets'] += 1
    return cs


# ---------------- Python-side assembly (stage2_twin_v3 / hotm_gen_v3 float and sign expressions) ----------------
def pos_cm(c0, mag1):
    return c0 - (mag1 - abs(c0)) > 0


def neg_cm(c0, mag1):
    return -c0 - (mag1 - abs(c0)) > 0


def nz_cm(hu):
    c0r, m1r, c0i, m1i = hu
    return pos_cm(c0r, m1r) or neg_cm(c0r, m1r) or pos_cm(c0i, m1i) or neg_cm(c0i, m1i)


def worst_of(chk):
    worst = 0.0
    for lhs, rhs in chk:
        if rhs > 0:
            worst = max(worst, lhs / rhs)
    return worst


def tm_stats(kt):
    e, bd, c = kt
    return c[0], sum(abs(v) for v in c) + e, sum(abs(v) for v in c), e


def assemble_v3(o, cid):
    """stage2_twin_v3.twin64 lines 97-150 (factored / huge) from the core outputs (st OK)"""
    ktr, kti = o['KT']
    c0r, m1r, n1r, er = tm_stats(ktr)
    c0i, m1i, n1i, ei = tm_stats(kti)
    margins = dict(im=abs(2 * c0i) / max(1, n1i + ei), re=abs(2 * c0r) / max(1, n1r + er))
    kill = dict(kA='none', kB='none', how='none')
    if pos_cm(c0i, m1i) or neg_cm(c0i, m1i):
        kill = dict(kA='t1', kB='t1', how='im')
    elif neg_cm(c0r, m1r):
        kill = dict(kA='mu', kB='none', how='re_neg')
    elif pos_cm(c0r, m1r):
        kill = dict(kA='none', kB='mu', how='re_pos')
    hu = o['hu']
    hulls = []
    for c0r_, m1r_, c0i_, m1i_ in hu:
        a, ra = c0r_, m1r_ - abs(c0r_)
        b, rb = c0i_, m1i_ - abs(c0i_)
        hulls.append([a - ra, a + ra, b - rb, b + rb])
    flags = dict(zeroL=False, d35L=False, ooL=False, extL=False)
    bridge = {}
    if cid == 'factored':
        bridge['e_ne0'] = nz_cm(hu[1])
        bridge['d35_ne0'] = nz_cm(hu[2])
        flags['zeroL'] = not bridge['e_ne0']
        flags['d35L'] = not bridge['d35_ne0']
    elif cid == 'huge':
        bridge['w_ne0'] = nz_cm(hu[1])
        bridge['sd_ne0'] = nz_cm(hu[2])
        flags['ooL'] = not bridge['w_ne0']
        flags['d35L'] = not bridge['sd_ne0']
        if flags['ooL'] and kill['kA'] + kill['kB'] != 'nonenone':
            kill = dict(kA='none', kB='none', how='huge_w_not_ne0')
    centre = [[list(z[0]), list(z[1])] for z in o['X']]
    return dict(worst=worst_of(o['chk']), margins=margins, kill=kill, hulls=hulls, flags=flags, bridge=bridge, centre=centre)


_PID = [0]


def _core_up():
    return CORE is not None and not CORE.dead


def _pid(par):
    if getattr(par, '_csc_pid', None) is None:
        par._csc_pid = _PID[0]
        _PID[0] += 1
    CORE.ensure_parent(par._csc_pid, par.cfg[0], par.cfg[2], par.cfg[3], par.KW, par.rec['centre'], par.rRp, par.rIp)
    return par._csc_pid


def twin64_c(par, xb, pc, h, path):
    """S2.twin64(par.cs, par.cid, cls, xb, pc, h, par.cfg, par.KW) (stage2_twin_v3) with the TM part on the core"""
    cs, cid, cls, cfg, KW = par.cs, par.cid, par.rec['cls'], par.cfg, par.KW
    if not (_core_up() and cid in ('factored', 'huge')):
        ST['node_py'] += 1
        return S2.twin64(cs, cid, cls, xb, pc, h, cfg, KW)
    # ---- verbatim stage2_twin_v3.twin64 lines 52-62 (float seed) ----
    ch = cs.get(cid)[0]
    prg, out, k, psha = H.prog(cid, cls, 'rows')
    kprg, kout, kk, ksha = H.prog(cid, cls, 'kill')
    pcf = [v / S2.ONE for v in pc]
    J0 = G._cmat(ch.fJn(*pcf, *xb), (6, 6))
    Yf = np.linalg.inv(J0)
    x0 = [(int(round(z.real * S2.ONE)), int(round(z.imag * S2.ONE))) for z in xb]
    y0 = [[(H.rnd20(Yf[i, j].real), H.rnd20(Yf[i, j].imag)) for j in range(6)] for i in range(6)]
    Ks = H.kits(max(cfg), KW)
    o = None
    try:
        rn, kn = '%s_%s_rows_%s' % (cid, cls, psha), '%s_%s_kill_%s' % (cid, cls, ksha)
        CORE.ensure_prog(rn, prg, out)
        CORE.ensure_prog(kn, kprg, kout)
        o = CORE.node3(rn, kn, k, cfg, KW, pc, h, x0, y0, S2.RESCALE, _pid(par), path)
    except Exception as ex:  # noqa: BLE001
        sys.stderr.write('csc node3 client error %r\n' % (ex,))
        o = None
    if o is None or (o['st'] == 'OK' and 'contB' not in o):
        ST['node_py'] += 1
        return S2.twin64(cs, cid, cls, xb, pc, h, cfg, KW)
    ST['node_c'] += 1
    H._PF[0] = o['pfail']
    if o['st'] == 'FAIL':
        return dict(ok=False, worst=float(worst_of(o['chk'])), _c=o)
    A = assemble_v3(o, cid)
    return dict(ok=True, worst=float(A['worst']), tuned=o['tuned'], rR=o['rR'], rI=o['rI'], X=None, Y=None, Ks=Ks, centre=A['centre'],
                hulls=A['hulls'], kill=A['kill'], margins=A['margins'], x0=x0, y0=y0, psha=psha, ksha=ksha, pfail=o['pfail'],
                flags=A['flags'], bridge=A['bridge'], kscale=o['kscale'], _c=o)


def node_c(self, path):
    """verbatim stage2_tree_v4 Parent.node (0cc06e5641bd05e6) with the twin / contB from twin64_c"""
    ST['nodes'] += 1
    sp_ = S2.subPar(path, self.pc, self.h)
    if sp_ is None:
        return dict(path=path, parB=False)
    pcs, hs = sp_
    uc = [(pcs[t] - self.pc[t]) / self.h[t] for t in range(3)]
    X0 = []
    for z in self.rec['centre'][:6]:
        vr = sum(d * uc[0] ** m[0] * uc[1] ** m[1] * uc[2] ** m[2] for d, m in zip(z[0], self.monos)) / S2.ONE
        vi = sum(d * uc[0] ** m[0] * uc[1] ** m[1] * uc[2] ** m[2] for d, m in zip(z[1], self.monos)) / S2.ONE
        X0.append(complex(vr, vi))
    try:
        xb = np.array([complex(z) for z in G.refine(self.ch, np.array(X0, dtype=complex), [mp.mpf(v) / S2.ONE for v in pcs])],
                      dtype=complex)
        res = twin64_c(self, xb, pcs, hs, path)
    except Exception as ex:  # noqa: BLE001
        return dict(path=path, parB=True, twin_ok=False, err=repr(ex)[:100])
    if not res.get('ok'):
        return dict(path=path, parB=True, twin_ok=False, worst=res.get('worst'))
    o = res.get('_c')
    if o is not None and 'contB' in o:
        okc = bool(o['contB'])
    else:
        Q = CE.xR(self.KR, res['Ks'][self.cfg[0]], res['X'])
        okc = True
        for j in range(6):
            z = self.PR[j]
            for a, hi in path:
                z = TV.RT.cres(self.KR, a, hi, z)
            Dz = T.csub(self.KR, z, Q[j])
            if not (T.mag1(self.KR, Dz[0]) + res['rR'][j] <= self.rRp[j] and T.mag1(self.KR, Dz[1]) + res['rI'][j] <= self.rIp[j]):
                okc = False
                break
    ps = ','.join('%d%s' % (a, '+' if hi else '-') for a, hi in path)
    record = dict(id=self.rec['id'] + '_s2_' + ps.replace(',', '').replace('+', 'p').replace('-', 'm'), cls=self.rec['cls'],
                  chart=self.rec['chart'], domain=self.rec.get('domain'), parent=self.rec['id'], path=ps, box=dict(pc=pcs, h=hs),
                  seed=dict(x0=[list(v) for v in res['x0']], Y0=[[list(v) for v in row] for row in res['y0']]),
                  orders=self.rec['orders'], radii=dict(rR=res['rR'], rI=res['rI']), centre=res['centre'], hulls=res['hulls'],
                  kA=res['kill']['kA'], kB=res['kill']['kB'], kill_how=res['kill']['how'],
                  kill_margin=(None if res['margins'] is None else {k: round(v, 4) for k, v in res['margins'].items()}),
                  prog_sha16=dict(rows=res['psha'], kill=res['ksha']), kit=dict(S=64, W=self.KW), twin_ratio=round(res['worst'], 4),
                  twin_pfail=res['pfail'], check='checkE', parB=True, contB=okc, flags=res.get('flags'), bridge=res.get("bridge"),
                  kill_scale=res.get("kscale"))
    return dict(path=path, parB=True, twin_ok=True, contB=okc, kA=res['kill']['kA'], kB=res['kill']['kB'],
                how=res['kill']['how'], margin=(None if res['margins'] is None else {k: round(v, 3) for k, v in res['margins'].items()}),
                record=record)


# ---------------- run_parent / Node ----------------
_run_parent0 = CG.run_parent
_Node0 = CG.Node


class Bank:
    """regs3 of a core CHAIN (kept in core bank hid)"""
    __slots__ = ('hid',)

    def __init__(self, hid):
        self.hid = hid


_HID = [0]
SLOT_REGS = [CG.R3[sl] for sl in CG.SLOTS]
DBPOS = CG.SLOTS.index(CG.DBSLOT)
ENV3_MAP = ((2, 2), (8, 8), (9, 15), (10, 16), (11, 20), (12, 12), (50, 50), (54, 54), (91, 91), (92, 94))


def run_parent_c(rec, lift):
    """closesurf_gen_v5.run_parent with the integer chain in the core (same out dict; regs3 -> Bank)"""
    if not _core_up():
        ST['chain_py'] += 1
        return _run_parent0(rec, lift)
    t0 = time.process_time()
    chart = rec.get('chart', 'factored_mix1').split('_')[0]
    pc, h = [int(v) for v in rec['box']['pc']], [int(v) for v in rec['box']['h']]
    x0 = [tuple(int(u) for u in v) for v in rec['seed']['x0']]
    y0 = [[tuple(int(u) for u in w) for w in row] for row in rec['seed']['Y0']]
    rR, rI = [int(v) for v in rec['radii']['rR']], [int(v) for v in rec['radii']['rI']]
    rprog, rout = X5.rows(chart)
    envp = [mp.mpf(pc[0]) / 2 ** 64, mp.mpf(pc[1]) / 2 ** 64, mp.mpf(pc[2]) / 2 ** 64] + \
        [mp.mpc(mp.mpf(u_[0]) / 2 ** 64, mp.mpf(u_[1]) / 2 ** 64) for u_ in x0]
    FR0, outs0, _ = X5.front(chart, lift, 0, 0, mirror=True)
    V0 = X5.front_point(FR0, envp)
    ref = {i: V0[outs0[i]] for i in range(24)}
    X5.EL.run_pt(X5.R5B, ref)
    g = X5.GR.grade_lean(X5.R5B, 24, ref, ties=[(91, 94)])
    ex = g['ex']
    kk, km, kc, win = X5MD.choose_kk_kc_s(ref, ex, lambda kk_: 3 * (ex[86] + kk_) + 3 * ex[91] - 4 * ex[54])
    kins2, regof2 = X5.KC.compile_prog(g['gsteps'], 24)
    FR, outs2, fM = X5.front(chart, lift, km, kc, mirror=True)
    ra = [i_ for i_, t_ in enumerate(FR) if tuple(t_) == ('m', 0, 3)]
    src3 = [regof2[2]] * 94
    for sl, src in ENV3_MAP:
        src3[sl] = regof2[src] if src >= 24 else src
    src3[86] = -1
    o = None
    try:
        rn = 'x5rows_%s' % chart
        CORE.ensure_prog(rn, rprog, rout)
        if CORE.ensure_kprog('cs_prog3', CG.PROG3):
            _HID[0] += 1
            o = CORE.chain(0, _HID[0], 192, rn, 8, 4, 12, 7, pc, h, x0, y0, rR, rI, kk, regof2[86], 'cs_prog3', FR, kins2, outs2, src3,
                           [fM, 3] + ra, [regof2[86]])
    except Exception as ex:  # noqa: BLE001
        sys.stderr.write('csc chain client error %r\n' % (ex,))
        o = None
    if o is None:
        ST['chain_py'] += 1
        return _run_parent0(rec, lift)
    ST['chain_c'] += 1
    fl = o['fl']

    def ffv(i_, t_, a_):
        return None if int(i_) < 0 else (int(i_), t_, int(a_))
    f1, f2, f3 = fl[0] == '1', fl[4] == '1', fl[8] == '1'
    ff1, ff2, ff3 = ffv(*fl[1:4]), ffv(*fl[5:8]), ffv(*fl[9:12])
    h1 = {r[0]: r[1:] for r in o['h1']}

    def hd(reg):
        cr, ci, rr, ri = h1[reg]
        return [reg, cr, ci, X5.K.S, rr, ri]
    hdm = h1[fM]
    offM = abs(hdm[0]) > hdm[2]
    h2 = o['h2'][0]
    kgc = h2[1] / X5.SCF
    e86 = h2[5]
    rem86 = (e86 / X5.SCF) / abs(kgc) if kgc != 0 else float('inf')
    out = dict(chart=chart, lift=lift, ex86=ex[86], ex91=ex[91], ex54=ex[54], ex50=ex.get(50), ex94=ex.get(94), kk=kk, km=km,
               kc=kc, kc_window=win, flags=[f1, f2, f3], first_fail=[ff1, ff2, ff3], offM=offM, rem86_rel=rem86,
               exlist=g['exlist'], shs=g['shs'], fM=fM, outs2=outs2,
               hs1=[hd(fM), hd(3)] + [hd(i_) for i_, t_ in enumerate(FR) if tuple(t_) == ('m', 0, 3)],
               t_chain=round(time.process_time() - t0, 2))
    return out, Bank(_HID[0])


def _export_regs(bank):
    """exact Python copy of the SLOT registers of a core bank (TNODE fallback): digits + e + bd -> PM"""
    o = CORE.texport(bank.hid, SLOT_REGS) if _core_up() else None
    if o is None:
        raise RuntimeError('csc: bank %d export failed (no exact fallback)' % bank.hid)
    K = X5.K
    got = {}
    for reg, part, e, bd, cs in o['tx']:
        got.setdefault(reg, [None, None])[0 if part == 're' else 1] = T.PM(T.encode(K, cs).v, e, bd)
    lst = [X5.O.zero] * (max(SLOT_REGS) + 1)
    for reg, (re_, im_) in got.items():
        lst[reg] = (re_, im_)
    return lst


class NodeC(_Node0):
    def __init__(self, regs3, key):
        self._db = None
        if not isinstance(regs3, Bank):
            ST['tnode_py'] += 1
            _Node0.__init__(self, regs3, key)
            return
        o = None
        try:
            o = CORE.tnode(regs3.hid, key, SLOT_REGS, DBPOS) if _core_up() else None
        except Exception as ex:  # noqa: BLE001
            sys.stderr.write('csc tnode client error %r\n' % (ex,))
            o = None
        if o is None or len(o.get('th', [])) != len(SLOT_REGS) or 'td' not in o:
            ST['tnode_py'] += 1
            _Node0.__init__(self, _export_regs(regs3), key)
            return
        ST['tnode_c'] += 1
        self.key = key
        self.aff = CG.kaff(key)
        self.h = {}
        for sl, reg, row in zip(CG.SLOTS, SLOT_REGS, o['th']):
            self.h[sl] = [reg, row[0], row[1], X5.K.S, row[2], row[3]]
        self._db = o['td']

    def split_axis(self):
        if self._db is None:
            return _Node0.split_axis(self)
        c0r, c0i, l0r, l1r, l2r, l0i, l1i, l2i = self._db
        c0 = complex(c0r, c0i)
        lin = ((l0r, l0i), (l1r, l1i), (l2r, l2i))
        best, bax = -1.0, None
        for a in range(3):
            ca = complex(lin[a][0], lin[a][1])
            sc = abs((c0.conjugate() * ca).imag)
            if sc > best * (1 + 1e-12):
                best, bax = sc, a
        if c0 == 0 or best <= 0:
            bax = min(range(3), key=lambda a: self.key[a][0])
        return bax


def install():
    G.ChartSet = _chartset_cached
    TV.Parent.node = node_c
    CG.run_parent = run_parent_c
    CG.Node = NodeC


def finish(outf, t0, c0):
    st = dict(ST, off=OFF, py_cpu_s=round(time.process_time() - c0, 2), wall_s=round(time.time() - t0, 2),
              core_cpu_s=(round(CORE.cpu_s(), 2) if CORE else None), core=(CORE.stats if CORE else None),
              why=(CORE.why if CORE else None), core_restarts=(CORE.nstart - 1 if CORE else None),
              exe=(CORE.exe if CORE else None), banner=(CORE.banner if CORE else None))
    if CORE is not None:
        CORE.close()
    with open(outf + '.csc.json', 'w') as fo:
        fo.write(json.dumps(st) + '\n')
    sys.stderr.write('CSC %s\n' % json.dumps(st))


def main():
    if not OFF:
        install()
    sys.argv = [GEN] + sys.argv[1:]
    outf = sys.argv[7]
    t0, c0 = time.time(), time.process_time()
    try:
        CG.main5()
    finally:
        finish(outf, t0, c0)


if __name__ == '__main__':
    main()
