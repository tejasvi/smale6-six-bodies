import sys, os, json, time, gzip, math
from fractions import Fraction as Fr
_a = list(sys.argv); sys.argv = [sys.argv[0]]
for p in ('@ROOT@/p08/py', '@ROOT@/p22/py'): sys.path.insert(0, p)
import ps_twin_v1 as PS, ea_kind_twin_v2 as K2
sys.argv = _a
EA, E1, EN, EM, LW = PS.EA, PS.E1, PS.EN, PS.EM, PS.LW; CB0 = (Fr(0),) * 4
def short(c):
    return c
def try_pc(KM, O, env, path, sgn, info, want_text=True):
    PH = E1.ph(); G = PH.G; KW, OW = PH.wide_kit(); envw = PH.env_wide(KM, KW, env); R = G.run9(KW, OW, envw, PS.ps_steps(sgn))
    if R is None: info['why'] = 'flag'; return None
    gr, regof, regs = R; S = KW.S; exl = gr['exlist']; hds = {k: G.hd_of(KW, OW, regs, regof, k) for k in PS.ROWS}
    cb = {k: tuple(Fr(x) for x in E1.row_cb(S, exl[k] if k < len(exl) else 0, hds[k])) for k in PS.ROWS}
    if not (EA.lB(cb[35]) > 0 and EA.lB(cb[96]) > 0): info['why'] = 'GG or D holds 0'; return None
    r = cb[171]; sl, sh = EM.sqrt_lo(r[0]), EM.sqrt_hi(r[1])
    if not (r[0] > 0 and 0 < sl and sl * sl <= r[0] and r[1] <= sh * sh): info['why'] = 's bounds'; return None
    L = LW.lawLbl(cb[154], cb[155], LW.uMix1(sl, sh), sl, sh); info['law'] = L
    if not set(L) <= ({18, 31} if sh >= 1 else {18}): info['why'] = 'law'; return None
    Ob = [cb[186], cb[148], cb[187], cb[189], cb[190], cb[192], cb[191], cb[193]]; k = cb[10]; zc, cov, bad, seg = [], [], [], []
    info['rel'] = {n: rel(cb[n]) for n in (186, 148, 187, 189, 190, 192, 191, 193)}
    for zi, z in enumerate(PS.zetas()):
        if zi == 0: zX = PS.cmul(PS.cadd(PS.ONE, r), (1 / sh, 1 / sl, Fr(0), Fr(0)))
        else:
            X = PS.cmul(PS.cadd(PS.ONE, r), PS.cadd(PS.ONE, PS.cmul(r, z)), PS.rinv(r)); xc = complex(float((X[0] + X[1]) / 2), float((X[2] + X[3]) / 2)); rt = xc ** 0.5; rt = -rt if rt.real < 0 else rt
            cr, ci = EN.dyad(rt.real), EN.dyad(rt.imag); zc.append((cr, ci)); zX = EN.z_cb(cr, ci, X)
            if not cr > 0: info['why'] = 'zc centre'; return None
        for sa in (1, -1):
            lt = PS.letters(Ob, r, k, z, zX if sa == 1 else PS.cneg(zX)); j = len(cov); A = [lt[0], CB0, CB0, lt[1], lt[2]]; B = list(lt[3:]); c = K2.search_eabr(A, B, [])
            if c is None: bad.append(j); cov.append((Fr(0), []))
            else: cov.append(c); seg.append(len(c[1]))
            if bad and not info.get('all'): break
        if bad and not info.get('all'): break
    info['bad'] = bad; info['seg'] = seg
    if bad: info['why'] = 'labels'; return None
    if not want_text: return 'ok'
    rows = ', '.join(G.hull([regof[q]] + list(hds[q])) for q in PS.ROWS)
    return '.pc { path := %s, exL := %s, shs := %s, rows := [%s], sl := %s, sh := %s, zc := [%s], cov := [%s] }' % (G.lpath(path), G.ilist(gr['exlist']), json.dumps(gr['shs']), rows, E1.q(sl), E1.q(sh), ', '.join('(%s, %s)' % (E1.q(a), E1.q(b)) for a, b in zc), ', '.join('(%s, [%s])' % (E1.q(w), ', '.join(E1.q(x) for x in ws)) for w, ws in cov))
def rel(b):
    m = math.hypot(float(b[0] + b[1]) / 2, float(b[2] + b[3]) / 2); w = math.hypot(float(b[1] - b[0]) / 2, float(b[3] - b[2]) / 2); return round(w / m, 3) if m else 9e9
def rec_of(d):
    q = d.get('record') or d; return dict(pc=q['box']['pc'], h=q['box']['h'], x0=q['seed']['x0'], y0=q['seed']['Y0'], rR=q['radii']['rR'], rI=q['radii']['rI'])
def tree(G, KM, O, env, sgn, maxd, st, end, path=(), depth=0):
    st['nodes'] += 1
    if time.time() > end: st['cut'] += 1; return
    info = {}; ok = try_pc(KM, O, env, [list(p) for p in path], sgn, info, want_text=False)
    if ok: st['pc'] += 1; st['seg'].append(max(info['seg'])); st['dep'][depth] = st['dep'].get(depth, 0) + 1; return
    st['why'][info['why']] = st['why'].get(info['why'], 0) + 1
    if G.try_m(KM, O, env, [list(p) for p in path], sgn): st['m'] += 1; st['dep'][depth] = st['dep'].get(depth, 0) + 1; return
    if depth >= maxd: st['open'] += 1; st['openp'].append((''.join('%d%s' % (a, '-+'[b]) for a, b in path), info.get('why'), info.get('bad'), info.get('rel'))); return
    for half in (False, True): tree(G, KM, O, [G.RT.cres(KM, depth % 3, half, z) for z in env], sgn, maxd, st, end, path + ((depth % 3, half),), depth + 1)
def test():
    recf, rowf, out, maxd, secs = sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5]), float(sys.argv[6]); R = [l.rstrip('\n').split('\t') for l in open(rowf)]; h = {k: i for i, k in enumerate(R[0])}; L = [r for r in R[1:] if r[h['group']] == 'group D']; I = [int(x) for x in sys.argv[7:]]; ids = {L[i][h['cert_id']] for i in I}; recs = {}
    for l in gzip.open(recf, 'rt'):
        i = l.find('"id": "') + 7; k = l[i:l.index('"', i)]
        if k in ids: recs[k] = json.loads(l)
    G = E1.ph().G; o = open(out, 'w')
    for i in I:
        t0 = time.time(); r = L[i]; sgn = 1 if r[h['lift']] == 'A' else -1; KM, O, env = G.root_env(rec_of(recs[r[h['cert_id']]]), G.kits(64, 192)); info = {'all': 1}; try_pc(KM, O, env, [], sgn, info, want_text=False)
        st = dict(nodes=0, pc=0, m=0, open=0, cut=0, seg=[], dep={}, why={}, openp=[]); tree(G, KM, O, env, sgn, maxd, st, t0 + secs)
        print(i, r[h['cert_id']], r[h['lift']], 'nodes %d pc %d m %d open %d cut %d' % (st['nodes'], st['pc'], st['m'], st['open'], st['cut']), 'maxseg %s' % (max(st['seg']) if st['seg'] else None), 'depth %s' % sorted(st['dep'].items()), 'why %s' % st['why'], 'whole box: %s %s %s' % (info.get('why'), info.get('bad'), info.get('rel')), 'secs %.0f' % (time.time() - t0), 'open %s' % st['openp'][:3], sep='\t', file=o); o.flush()
if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'test': test()
