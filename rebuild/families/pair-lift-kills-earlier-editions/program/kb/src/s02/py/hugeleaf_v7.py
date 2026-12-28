""
import sys, json, os, importlib, collections, random, time, gzip, ast, signal
AR = sys.argv[:]; sys.argv = ['x', 'IN', 'OUT', '20', '900', '1', '012']; A = '@KIT@/kb/src/'; sys.path[:0] = [A + 's02/py']
PROG = (AR[2] if len(AR) > 2 else 'dz_prog_v9') if __name__ == '__main__' else os.environ.get('HL_PROG', 'dz_prog_v9')   # v2: as a module the program comes from env HL_PROG (dz_prog_v9 or dz_prog_far_v4)
if PROG != 'dz_prog_v9': sys.modules['dz_prog_v9'] = importlib.import_module(PROG)
import dz_group_v1 as GR, dz_x23_v1 as X
sys.argv = AR   # v2: the caller's argv back (the imports above read their own)
NEW = os.environ.get('HL_NEW', '0') == '1'   
if NEW:
    sys.path.insert(1, '@KIT@/kb/src/s19/k1h6/py'); _sa = list(sys.argv)
    import eleaf_v9 as EL, dz_prog_lstd_v1 as LS_, dz_prog_lfar_v1 as LFA_, fastbox_v1 as FB_
    sys.argv = _sa
    for _m in (LS_, LFA_): _m.C0, _m.BASE, _m.UB, _m.IV = GR.D.Z.P4.C0, GR.D.Z.P4.BASE, GR.D.Z.P4.UB, GR.D.Z.P4.IV
    NPROG = (LFA_ if PROG == 'dz_prog_far_v4' else LS_, {})   # light program of the new leaf: lfar for a far body 3, else lstd (as full_lift_v26)
D = GR.D; T, G, SZ, RT = GR.T, GR.G, GR.SZ, GR.RT; MR = X.MR; iv = lambda q: [int(v) for v in q]


def h2f(K, O, e9):
    """exact twin of CFDH.h2f / h2fOK: None if w (register 4) or sd (register 5) may be 0"""
    g = e9
    if not (MR.recipOK(K, g[4]) and MR.recipOK(K, g[5])): return None
    iw = MR.crecip(K, g[4]); ws = O.mul(g[4], MR.crecip(K, g[5]))
    return [g[0], g[1], g[2], g[3], iw, O.mul(g[5], iw), O.mul(g[6], g[4]), O.mul(g[7], ws), O.mul(g[8], ws)]


def root_env_huge(c, Ks):
    """kroot_gen_v3.root_env with the HUGE rows (RowsHM1) in place of the factored ones"""
    pc, h = iv(c['pc']), iv(c['h']); x0 = [tuple(int(u) for u in v) for v in c['x0']]; y0 = [[tuple(int(u) for u in w) for w in row] for row in c['y0']]; rR, rI = iv(c['rR']), iv(c['rI'])
    rprog, rout = G.X5.rows('huge'); Xc, _ = G.C.newton(Ks, 3, 6, 8, 4, pc, h, x0, y0, rprog, rout); KM = Ks[G.KMD]
    env = G.E.envMof(Ks[12], KM, 6, pc, h, rR, rI, G.E.xR(Ks[12], Ks[8], Xc))
    return KM, G.C.rops(KM), [G.C.getD(env, i, G.T.czero) for i in range(9)]


class HRec(GR.Rec):
    """a fresh HUGE record and its nine huge registers (root environment kept)"""
    def __init__(s, rec, p=None):
        s.p = []; s.ok = True; s.n = 0
        s.r = dict(box={k: iv(rec['box'][k]) for k in ('pc', 'h')}, seed=dict(x0=[iv(v) for v in rec['seed']['x0']], Y0=[[iv(v) for v in w] for w in rec['seed']['Y0']]), radii={k: iv(rec['radii'][k]) for k in ('rR', 'rI')})
        s.c = dict(pc=s.r['box']['pc'], h=s.r['box']['h'], x0=s.r['seed']['x0'], y0=s.r['seed']['Y0'], rR=s.r['radii']['rR'], rI=s.r['radii']['rI'])
        s.KM, _, s.env = root_env_huge(s.c, D.KS)

    def e9(s, rel):
        ""
        pc, h = [v / 2 ** 64 for v in s.c['pc']], [v / 2 ** 64 for v in s.c['h']]; env = s.env
        for ax, k in rel: env = [RT.cres(s.KM, ax, bool(k), z) for z in env]; h[ax] /= 2; pc[ax] += h[ax] if k else -h[ax]
        return h2f(D.K, D.O, [T.ccast(s.KM, D.K, z) for z in env[:9]]), (pc, h)

    def box(s, rel, sgn):
        """the leaf on the sub-box rel of this huge record (the registers converted by h2f)"""
        pc, h = [v / 2 ** 64 for v in s.c['pc']], [v / 2 ** 64 for v in s.c['h']]; env = s.env
        for ax, k in rel: env = [RT.cres(s.KM, ax, bool(k), z) for z in env]; h[ax] /= 2; pc[ax] += h[ax] if k else -h[ax]
        b = D.Box.__new__(D.Box); b.__dict__.update(lim=99, md=(1, 1), path=rel, kind=None, why='', ax=None, sgn=sgn, up=0, sc=0., e14=None, share=None, rel=[list(q) for q in rel], rec=s.c, bx=(pc, h))
        e9 = h2f(D.K, D.O, [T.ccast(s.KM, D.K, z) for z in env[:9]])
        if e9 is None: b.why = 'h2f'; return b
        mt = G.try_m(D.K, D.O, e9, [(int(a), bool(k)) for a, k in rel], sgn)
        if mt: b.kind = 'm'; b.tx = '.a (%s)' % mt; return b
        b.e9 = e9; rg = SZ.regs(D.K, D.O, e9)
        if rg is None: b.why = 'registers'; return b
        b.e14 = e9 + rg[0]; b.rtx = rg[1]; b.core(D.JS, False)
        def again(md): b.kind = None; b.why = ''; b.sc = 0.; [b.__dict__.pop(q, None) for q in ('fs', 'l1', 'tl', 'wd')]; b.core(D.JS, True)
        b.more(again)
        if NEW and not b.kind and b.e14 is not None:   # v6: the leaf without m5 on the same converted registers
            Z = D.Z; o, oc = Z.P4, Z._pc; Z.P4, Z._pc = NPROG
            try: e = FB_.base(EL, b)
            finally: Z.P4, Z._pc = o, oc
            if e.kind: e.kind = 'e'; return e
            b.why = (b.why or '?').split(' ')[0] + '/' + (e.why or '?').split(' ')[0]
        return b


class Late(Exception): pass


def _alarm(*a): raise Late()


def one(a):
    """one open part: (line fields, part record, path, W, lift, dm, secs) -> result dict (+ texts of the leaves if closed)"""
    cid, lift, start, path, rec, W, dm, secs = a; sgn = 1 if lift == 'A' else -1; t0 = time.time(); out = dict(cert_id=cid, lift=lift, start=start, path=path, prog=PROG)
    signal.signal(signal.SIGALRM, _alarm); signal.alarm(int(secs))
    try:
        D.setw(int(W)); R = HRec(rec); b = R.box([], sgn)
        if b.kind: out.update(status='leaf', kinds=b.kind, n=1); L = [b]
        else:
            out['why0'] = (b.why or '').split(' ')[0]; L = R.close([], sgn, dm) if dm > 0 else None
            if L: out.update(status='tree', kinds=''.join(sorted(q.kind for q in L)), n=len(L))
            else: out.update(status='open')
        signal.alarm(0)
        if out['status'] != 'open': out['texts'] = [dict(rel=q.rel, kind=q.kind, tx=q.tx) for q in L]; out['_rec'] = rec; out['_W'] = W
    except Late: out.update(status='late')
    except Exception as ex: signal.alarm(0); out.update(status='error', err=type(ex).__name__ + ' ' + str(ex)[:120])
    out['secs'] = round(time.time() - t0, 1); return out


def parts(fn, maxlines):
    ""
    f = gzip.open(fn, 'rt') if fn.endswith('.gz') else open(fn); n = 0; ev = int(os.environ.get('HL_EVERY', '1')); cmu = os.environ.get('HL_MODE') == 'closedmu'; m = 0
    for l in f:
        o = json.loads(l)
        if o.get('closed') or 'parts' not in o: continue
        m += 1
        if (m - 1) % ev: continue
        n += 1
        if n > maxlines: break
        for p in o['parts']:
            tr = p['trees']; tr = ast.literal_eval(tr) if isinstance(tr, str) else tr
            if cmu:
                if not (list(tr) == ['all'] and len(tr['all']) == 1 and tr['all'][0][0] == '' and tr['all'][0][1] == 'mu'): continue
            elif os.environ.get('HL_MODE') == 'partial':   
                lab = {k for k, v in tr.items() if v}
                if not lab or 'all' in lab or {'ne1', 'z1'} <= lab: continue
            elif any(tr.values()): continue
            rec = p['record']; rec = ast.literal_eval(rec) if isinstance(rec, str) else rec
            yield o['cert_id'], o['lift'], o['start'], p['path'], rec, o['W']


if __name__ == '__main__':
    from multiprocessing import get_context
    fn, npr, maxl, dm, secs, outf = AR[1], int(AR[3]), int(AR[4]), int(AR[5]), float(AR[6]), AR[7]; txf = AR[8] if len(AR) > 8 else None
    J = [(c, lf, st, pa, rec, W, dm, secs) for c, lf, st, pa, rec, W in parts(fn, maxl)]; S = collections.Counter(); W_ = collections.Counter(); t0 = time.time()
    if os.environ.get('HL_REV') == '1': J.reverse()   # v4: from the end of the file (a second unit that meets the first one)
    if os.environ.get('HL_ONLY'):   # v5: only the parts named in the res.jsonl HL_ONLY with status open (a second pass, e.g. with the far program)
        want = set()
        for l in open(os.environ['HL_ONLY']):
            r = json.loads(l)
            if r['status'] == 'open': want.add((r['cert_id'], r['lift'], r['start'], r['path']))
        J = [j for j in J if (j[0], j[1], j[2], j[3]) in want]
    print('parts', len(J), 'program', PROG, 'dm', dm, 'secs', secs, flush=True)
    with open(outf, 'w') as fo, (open(txf, 'w') if txf else open(os.devnull, 'w')) as ft, get_context('fork').Pool(npr) as P:
        for r in P.imap_unordered(one, J, chunksize=1):
            tx = r.pop('texts', None); rc_ = r.pop('_rec', None); w_ = r.pop('_W', None); S[r['status']] += 1; W_[r.get('why0', '')] += 1; fo.write(json.dumps(r) + '\n'); fo.flush()
            if tx and txf: ft.write(json.dumps(dict(r, texts=tx, record=rc_, W=w_)) + '\n'); ft.flush()
    assert sum(S.values()) == len(J), (sum(S.values()), len(J))
    print('DONE parts', len(J), dict(S), 'first reasons', dict(W_.most_common(6)), '%.0f s' % (time.time() - t0), flush=True)
