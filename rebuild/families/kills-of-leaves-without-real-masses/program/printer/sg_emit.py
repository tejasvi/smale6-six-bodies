#!/usr/bin/env python3
# sg_emit.py FAM OUTDIR [RMOD-substring] [PART]: kill modules (product form) and row modules for the rows without real masses; one group per root module of C143L1.E4.Rt
#   OUTDIR/RT0A/Sg/K/<cell>/<name>_p<j>.lean : per certified leaf the evidence (whole leaf: posTc; else mlitOK and a tree of sub-boxes) and dead_<nm>_<k>
#   OUTDIR/RT0A/Sg/Rw/<cell>/<name>.lean     : dead_<nm> : DeadSetR (treeImgV ..), as a plain statement (= RCLOC.EdgeW.DeadSetR)
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sg_prod import *
import tm2x
HEAD = 'set_option autoImplicit false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\n'
def I(x): return int(round(float(x) * 2.0 ** 80))
def rec(zz, VV, r):
    a = [I(x) for x in zz] + [int(float(x) * 2.0 ** 80) + 2 for x in r] + [I(VV[i][t]) for i in range(12) for t in range(3)]; return a
def treetxt(t, W):
    if t[0] == 'r':
        a = rec(*t[1]); P = 0
        for i, x in enumerate(a): assert abs(x) < 1 << (W - 1); P |= (x + (1 << (W - 1))) << (W * i)
        return '(.r 0x%x %s)' % (P, 'true' if t[2] else 'false')
    return '(.nd %d %s %s)' % (t[1], treetxt(t[2], W), treetxt(t[3], W))
def width(t): return max(abs(x) for x in rec(*t[1])).bit_length() + 2 if t[0] == 'r' else max(width(t[2]), width(t[3]))
def ncount(t): return 1 if t[0] == 'r' else ncount(t[2]) + ncount(t[3])
CUT = int(os.environ.get('SGCUT', '0'))   # trees with more boxes are written as many small theorems (one kernel check per CUT boxes), joined by RT0A.Sg.refNd
def split_tree(id_, T, W, D, K):   # text of the pieces, term of the tree, proof of RefTree2
    out = []; n = [0, 0]; Ml = '(mlOf Ml_%s)' % id_
    def go(t, lo, hi):
        if ncount(t) <= CUT:
            i = n[0]; n[0] += 1; out.append('noncomputable def T_%s_%d : RT2 := %s\ntheorem rt_%s_%d : RefTree2 %s %d %s %s.kce %s %s T_%s_%d := by\n  first\n  | exact RT0A.P384.refTree2_of_G _ rfl _ _ _ _ _ _ (by decide +kernel)\n  | exact RT0A.P512.refTree2_of_G _ rfl _ _ _ _ _ _ (by decide +kernel)\n' % (id_, i, treetxt(t, W), id_, i, D, W, Ml, K, lo, hi, id_, i)); return 'T_%s_%d' % (id_, i), 'rt_%s_%d' % (id_, i)
        j = n[1]; n[1] += 1; x = t[1]; mid_ = '((%s %d + %s %d) / 2)' % (lo, x, hi, x); h1, l1 = 'hi_%s_%d' % (id_, j), 'lo_%s_%d' % (id_, j)
        out.append('noncomputable def %s : Nat → Int := setF %s %d %s\nnoncomputable def %s : Nat → Int := setF %s %d %s\n' % (h1, hi, x, mid_, l1, lo, x, mid_)); a_, b_ = go(t[2], lo, h1), go(t[3], l1, hi); return '(.nd %d %s %s)' % (x, a_[0], b_[0]), '(RT0A.Sg.refNd %s %s)' % (a_[1], b_[1])
    h = 'noncomputable def lo_%s : Nat → Int := fun t => %s.pc t - %s.h t\nnoncomputable def hi_%s : Nat → Int := fun t => %s.pc t + %s.h t\n' % (id_, D, D, id_, D, D); term, pr = go(T, 'lo_' + id_, 'hi_' + id_); return h + ''.join(out), term, pr
def mixed(P, ch, sel):   # True where the sign of Im(Nm conj Dn) differs between the corners and the centre of a leaf (zeros by Newton)
    F, fo = chart(ch); N, D = fo[0 if len(fo) == 1 else (1 if ch.startswith('mx3c8') or 'c7dev' in ch or 'dev' not in ch else (0 if 'c6dev' in ch else 2))]; sg = []
    for c in [(0, 0, 0)] + [(a, b, c_) for a in (-1, 1) for b in (-1, 1) for c_ in (-1, 1)]:
        d = np.array(c)[None] * P.h[sel]; pr = [(P.pc[sel, t] + d[:, t]).astype(complex) for t in range(3)]; z = (P.cR[sel] + np.einsum('njt,nt->nj', P.V[sel, :6], d)) + 1j * (P.cI[sel] + np.einsum('njt,nt->nj', P.V[sel, 6:], d))
        for it in range(5): f, J = FJ(F, pr + [z[:, j] for j in range(6)]); z = z - np.linalg.solve(J[:, :, 3:], f[:, :, None])[:, :, 0]
        m = {}; e = [x for x in pr] + [z[:, j] for j in range(6)]; sg.append(np.sign((pt_(N.ce, e, m) * np.conj(pt_(D.ce, e, m))).imag))
    sg = np.array(sg); return (sg.min(0) < 0) & (sg.max(0) > 0)
def pt_(c, e, m):   # value at points
    i = id(c)
    if i in m: return m[i]
    t = c[0]; f = lambda x: pt_(x, e, m)
    r = complex(c[1], c[2]) if t == 'c' else (e[c[1]] if t == 'v' else (f(c[1]) + f(c[2]) if t == 'add' else (f(c[1]) - f(c[2]) if t == 'sub' else (f(c[1]) * f(c[2]) if t == 'mul' else (-f(c[1]) if t == 'neg' else np.conj(f(c[1])))))))
    m[i] = r; return r
SLK = int(os.environ.get('SGSL', '48')); SRL = int(os.environ.get('SGREL', '5'))
def exact_ml(D, ch, SRL=SRL):   # slope bounds from the exact integer twin of the order-2 arithmetic, enlarged by 2^-5 and 2^36 (1 + sum |Y|) units (the packed check rounds more coarsely, also in the columns with slope 0: up to 2^34 units seen)
    E, M = tm2x.Mm_(D, chart(ch)[0]); out = []
    for a, r in enumerate(M): add = (1 << SLK) + (sum(abs(y) for y in D['Y'][a]) >> (80 - SLK)); out.append([(lambda g: g + ((g >> SRL) if SRL >= 0 else (g << -SRL)) + add)(E.mag(x)) for x in r])
    return out
def evidence_deep(ch, L):   # second round: larger trees; the slack of the slope bounds goes down step by step (doubled, 1.5, 1.25, 1/16) until a small tree exists
    P = Par(L); w = whole(P, ch); q = np.stack([x[0] for x in w], 1); out = [None] * len(L); sel = []
    pref = {'c6dev': 0, 'c7dev': 1, 'c8dev': 1, 'c9dev': 2}[[k for k in ('c6dev', 'c7dev', 'c8dev', 'c9dev') if k in ch][0]] if 'dev' in ch else 1; oth = [(pref + 1) % 3, (pref + 2) % 3]
    for i in range(len(L)):
        f = pref if q[i, pref] < .9 else int(q[i].argmin())
        if q[i, f] < .98: out[i] = ('w', f, bool(w[f][1][i]))
        else: sel.append(i)
    if sel: sel = np.array(sel); mix = mixed(P, ch, sel); sel = [int(i) for i in sel[~mix]]
    best = {}; todo = list(sel)
    for rel, pm, dp in ((0, 60, 9), (2, 60, 9), (4, 60, 10), (0, 200, 12), (2, 200, 12), (4, 300, 14), (6, 60, 12), (0, 200, 40), (4, 200, 40), (6, 300, 40)):   # all three forms, the smallest tree counts (the kernel time goes with the number of boxes)
        cb = {}
        for f in [pref] + oth:
            if not todo: break
            tr, cn, M = trees(P, ch, np.array(todo, dtype=int), f, maxd=dp, rel=rel, pmax=pm)
            for i, t in tr.items():
                if t is not None and (i not in cb or cn[i] < cb[i]): cb[i] = cn[i]; best[i] = (f, t, rel)
        todo = [i for i in todo if i not in best]
    for i, (f, t, rel) in best.items(): out[i] = ('t', f, width(t), exact_ml(L[i], ch, rel), t)
    return out
def evidence(ch, L):   # list of leaves (dicts) -> list of ('w', form, sg) | ('t', form, W, Ml, tree)
    P = Par(L); w = whole(P, ch); q = np.stack([x[0] for x in w], 1); out = [None] * len(L); sel = []
    nf = len(chart(ch)[1]); pref = 0 if nf == 1 else ({'c6dev': 0, 'c7dev': 1, 'c8dev': 1, 'c9dev': 2}[[k for k in ('c6dev', 'c7dev', 'c8dev', 'c9dev') if k in ch][0]] if 'dev' in ch else 1)
    for i in range(len(L)):
        f = pref if q[i, pref] < .9 else int(q[i].argmin())
        if q[i, f] < .98: out[i] = ('w', f, bool(w[f][1][i]))
        else: sel.append(i)
    if sel:
        sel = np.array(sel); best = {}; mix = mixed(P, ch, sel); sel = sel[~mix]   # real masses inside the leaf: no sign test can close it
    if len(sel):
        todo = sel
        for f, md in (((pref, 6), ((pref + 1) % 3, 5), ((pref + 2) % 3, 5), (pref, 11)) if nf == 3 else ((0, 11),)):   # preferred form first; the others only for leaves that stay open
            if not len(todo): break
            tr, cn, M = trees(P, ch, todo, f, maxd=md)
            for i, t in tr.items():
                if t is not None: best[i] = (f, t, M[i].copy())
            todo = np.array([i for i in todo if int(i) not in best], dtype=int)
        for i in sel:
            i = int(i)
            if i in best: f, t, Mi = best[i]; out[i] = ('t', f, width(t), exact_ml(L[i], ch), t)
    return out
ONLY = set((c[0], c[1], int(c[2])) for c in (l.split() for l in open(os.environ['SGONLY']))) if os.environ.get('SGONLY') else None   # only these leaves (root module, set, leaf)
def emit(ch, rm, group, out, part=120):   # group: list of roots of one root module
    cell, name = rm.split('.')[-2:]; txt = open(SRC + rm.replace('.', '/') + '.lean').read(); inst = set(re.findall(r'TreeOKG C143L1\.E3\.ChR\.%s\.(chart\w+) ' % ch, txt)); assert len(inst) == 1, inst; inst = inst.pop(); CH = 'C143L1.E3.ChR.%s.%s' % (ch, inst); F = 'C143L1.E3.Ch.%s.F' % ch; S = 'RT0A.Sg.Ch.%s' % ch; ML = {}; items = []; opn = []; stat = dict(whole=0, tree=0, boxes=0)
    for r in group:
        for k, (m, i) in enumerate(r[3]):
            if ONLY is not None and (rm, r[2], k) not in ONLY: continue
            if m not in ML: ML[m] = lmod(m)
            items.append((r[2], k, m, i, ML[m][i]))
    ev_ = []
    evid = evidence_deep if os.environ.get('SGDEEP') == '1' else evidence; TG = os.environ.get('SGTAG', ''); npr = int(os.environ.get('SGNP', '1')); bs = 600 if npr == 1 else (150 if evid is evidence else 40); B_ = [[x[4] for x in items[s:s + bs]] for s in range(0, len(items), bs)]
    if npr == 1 or len(B_) < 3:
        for b_ in B_: ev_ += evid(ch, b_)
    else:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(min(npr, len(B_))) as ex:
            for r_ in ex.map(evid, [ch] * len(B_), B_): ev_ += r_
    parts = []; cur = []; c = 0; badset = set(x[0] for x, e in zip(items, ev_) if e is None) if os.environ.get('SGSKIP') == '1' else set(); skp = 0   # sets with an open leaf: only the open leaves are noted, nothing is written
    for x, e in zip(items, ev_):
        if e is not None and x[0] in badset: skp += 1; continue
        if e is None: opn.append((x[0], x[1], x[2], x[3])); continue
        w = 1 if e[0] == 'w' else 2 + ncount(e[4]); stat['whole' if e[0] == 'w' else 'tree'] += 1; stat['boxes'] += 0 if e[0] == 'w' else ncount(e[4])
        if c + w > part and cur: parts.append(cur); cur = []; c = 0
        cur.append((x, e)); c += w
    if cur: parts.append(cur)
    files = []; where = {}
    for j, pt in enumerate(parts):
        mod = 'RT0A.Sg.K.%s.%s%s_p%d' % (cell, name, TG, j); L = sorted(set(x[2] for x, e in pt)); tr = any(e[0] == 't' for x, e in pt)
        t = 'import C143L1.RefineV2\nimport RT0A.P384.RefV1\nimport RT0A.P512.RefV1\nimport %s\n' % ('RT0A.Sg.Ch.' + ch) + ('import RT0A.Sg.RefNdV1\n' if CUT else '') + ''.join('import %s\n' % m for m in L) + '\n' + HEAD
        t += '\n/-! # %s (regT0a, generated by py/sg_emit.py): %d certified leaves of %s without real masses; %s, packed checks (RT0A.P384) -/\n\nnamespace %s\n\nopen HA1.GK HA1.GK.TM2 C143L1\n\n' % (mod, len(pt), rm, 'kill in product form (RT0A.Sg)', mod)
        if tr: t += 'theorem vb : RT0A.P384.vbC %s = true := by decide +kernel\ntheorem vb5 : RT0A.P512.vbC %s = true := by decide +kernel\n\n' % (F, F)
        for (nm, k, m, i, _), e in pt:
            id_ = '%s_%d' % (nm, k); D = '(DofP 3 6 %s.W %s (%s.Ps.getD %d 0))' % (m, F, m, i); K = '%s.kill%d_%s' % (S, e[1], inst); where[(nm, k)] = mod
            if e[0] == 'w':
                sg = 'true' if e[2] else 'false'; t += 'theorem kk_%s : C147LB.posTc %s (%s.kce %s) = true := by\n  first\n  | exact RT0A.P384.posTc_of_posG _ _ (by decide +kernel)\n  | exact RT0A.P512.posTc_of_posG _ _ (by decide +kernel)\n' % (id_, D, K, sg)
                pr = 'leaf_dead %s %s R _ _ h %s kk_%s' % (CH, K, sg, id_)
            else:
                W, Ml, T = e[2], e[3], e[4]
                if CUT and ncount(T) > CUT:
                    tx_, term, prf = split_tree(id_, T, W, D, K); t += 'noncomputable def Ml_%s : List (List Int) := [%s]\n' % (id_, ', '.join('[' + ', '.join(map(str, r)) + ']' for r in Ml)) + tx_
                    t += 'theorem ml_%s : mlitOK %s (mlOf Ml_%s) = true := by\n  first\n  | exact RT0A.P384.mlitOK_of_V _ vb _ (by decide +kernel)\n  | exact RT0A.P512.mlitOK_of_V _ vb5 _ (by decide +kernel)\n  | decide +kernel\n' % (id_, D, id_)
                    t += 'noncomputable def T_%s : RT2 := %s\ntheorem kk_%s : mlitOK %s (mlOf Ml_%s) = true ∧ RefTree2 %s %d (mlOf Ml_%s) %s.kce (fun t => %s.pc t - %s.h t) (fun t => %s.pc t + %s.h t) T_%s :=\n  ⟨ml_%s, %s⟩\n' % (id_, term, id_, D, id_, D, W, id_, K, D, D, D, D, id_, id_, prf)
                else:
                    t += 'noncomputable def Ml_%s : List (List Int) := [%s]\n' % (id_, ', '.join('[' + ', '.join(map(str, r)) + ']' for r in Ml)); t += 'noncomputable def T_%s : RT2 := %s\n' % (id_, treetxt(T, W))
                    t += 'theorem kk_%s : mlitOK %s (mlOf Ml_%s) = true ∧ RefTree2 %s %d (mlOf Ml_%s) %s.kce (fun t => %s.pc t - %s.h t) (fun t => %s.pc t + %s.h t) T_%s := by\n  first\n  | exact RT0A.P384.refined_of_G _ vb _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)\n  | exact RT0A.P512.refined_of_G _ vb5 _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)\n  | exact ⟨by decide +kernel, RT0A.P384.refTree2_of_G _ rfl _ _ _ _ _ _ (by decide +kernel)⟩\n' % (id_, D, id_, D, W, id_, K, D, D, D, D, id_)
                pr = 'leaf_deadE2 %s %s R _ _ h (.refine %d Ml_%s T_%s) kk_%s' % (CH, K, W, id_, id_, id_)
            t += 'theorem dead_%s (R : Fin 5 → CRect) (h : LeafOKV %s R %s (%s.cbOf %d)) :\n    ∀ b ∈ leafImgV %s %s (%s.cbOf %d), b.Rel → (b.bm5 / b.bm1).im ≠ 0 :=\n  %s\n' % (id_, CH, D, m, i, CH, D, m, i, pr)
        t += '\nend %s\n' % mod; fn = out + '/' + mod.replace('.', '/') + '.lean'; os.makedirs(os.path.dirname(fn), exist_ok=True); open(fn, 'w').write(t); files.append(mod)
    # rows
    mod = 'RT0A.Sg.Rw.%s.%s%s' % (cell, name, TG); txt = open(SRC + rm.replace('.', '/') + '.lean').read(); t = 'import RT0A.Sg.GlueV2\nimport %s\n' % rm + ''.join('import %s\n' % m for m in files) + '\n' + HEAD
    t += '\n/-! # %s (regT0a, generated by py/sg_emit.py): the rows of %s whose masses are never real, the root set is dead (= RCLOC.EdgeW.DeadSetR) -/\n\nnamespace %s\n\nopen HA1.GK HA1.GK.TM2 C143L1\n\n' % (mod, rm, mod); ax = []
    for r in group:
        nm = r[2]
        if any((nm, k) not in where for k in range(len(r[3]))): continue
        st = re.search(r'^theorem T_%s : TreeOK(\w) (\S+) R_%s cf_%s cb_%s (.*?)\bt_%s (\S+) :=' % (nm, nm, nm, nm, nm), txt, re.M); kind, C_, drop, cellC = st.group(1), st.group(2), st.group(3).strip(), st.group(4); assert C_ == CH and kind == 'G', st.group(0)[:200]
        tt = re.search(r'^noncomputable def t_%s : STree := (.*)$' % nm, txt, re.M).group(1); toks = re.findall(r'\(|\)|\.\w+|-?\d+', tt); p = 0
        def go():
            nonlocal p
            assert toks[p] == '('; p += 1; k = toks[p]; p += 1
            if k == '.node':
                p += 1
                if toks[p] == '(': p += 3
                else: p += 1
                a = go(); b = go(); s = '⟨%s, %s⟩' % (a, b)
            elif k == '.cert': n_ = int(toks[p]); p += 1; s = '%s.dead_%s_%d _' % (where[(nm, n_)], nm, n_)
            else: p += 1; s = 'trivial'
            assert toks[p] == ')'; p += 1; return s
        pr = go()
        if (rm, nm) in PERM:   # leaves numbered through a permutation: proved in the order of the leaf modules
            pm = PERM[(rm, nm)]; inv = {}
            for k_ in range(len(r[3])): inv.setdefault(pm[k_], k_)
            js = sorted(inv)
            def bal(a_, b_):
                if b_ - a_ == 1: return '(.cert %d)' % js[a_], '%s.dead_%s_%d _' % (where[(nm, inv[js[a_]])], nm, inv[js[a_]])
                m_ = (a_ + b_) // 2; x, y = bal(a_, m_), bal(m_, b_); return '(.node 0 0 %s %s)' % (x[0], y[0]), '⟨%s, %s⟩' % (x[1], y[1])
            tb, pb = bal(0, len(js)); t += 'noncomputable def tb_%s : STree := %s\n' % (nm, tb)
            t += 'theorem pos_%s : RT0A.Sg.LeafDead %s %s.R_%s %s.cfc_%s %s.cbc_%s tb_%s :=\n    %s\n' % (nm, CH, rm, nm, rm, nm, rm, nm, nm, pb if pb.startswith('⟨') else '(' + pb + ')')
            pr = '(RT0A.Sg.leafDead_perm %s %s.R_%s %s.cfc_%s %s.cbc_%s %s.pm_%s tb_%s pos_%s %s.t_%s (by decide +kernel))' % (CH, rm, nm, rm, nm, rm, nm, rm, nm, nm, nm, rm, nm)
        img = 'treeImgV %s %s.cf_%s %s.cb_%s %s.t_%s %s' % (CH, rm, nm, rm, nm, rm, nm, cellC)
        t += 'theorem dead_%s : ∀ b ∈ %s, b.Rel → (b.bm5 / b.bm1).im ≠ 0 :=\n  RT0A.Sg.dead_tree %s %s.R_%s %s.cf_%s %s.cb_%s %s %s.t_%s %s %s.T_%s\n    %s\n' % (nm, img, CH, rm, nm, rm, nm, rm, nm, '_', rm, nm, cellC, rm, nm, pr if pr[0] in '⟨(' else '(' + pr + ')'); ax.append(nm)
    t += '\nend %s\n\n' % mod + ''.join('#print axioms %s.dead_%s\n' % (mod, nm) for nm in ax); fn = out + '/' + mod.replace('.', '/') + '.lean'; os.makedirs(os.path.dirname(fn), exist_ok=True); open(fn, 'w').write(t)
    return dict(rmod=rm, chart=ch, cell=cell, parts=files, rows=mod, roots=[r[2] for r in group], done=ax, open=opn, nleaves=len(items), skipped=skp, lmods=sorted(ML), **stat)
if __name__ == '__main__':
    fam, out = sys.argv[1:3]; sub = sys.argv[3] if len(sys.argv) > 3 else ''; part = int(sys.argv[4]) if len(sys.argv) > 4 else 120; G = {}
    for r in roots(fam, sub): G.setdefault((r[0], r[1]), []).append(r)
    os.makedirs(out, exist_ok=True)
    os.makedirs(out + '/man', exist_ok=True)
    with open(out + '/man/%s_%s%s.jsonl' % (fam, sub.replace('.', '_') or 'all', os.environ.get('SGTAG', '')), 'w') as mf:
        for (ch, rm), g in sorted(G.items()):
            t0 = time.time(); d = emit(ch, rm, g, out, part); mf.write(json.dumps(d) + '\n'); mf.flush(); print(rm.split('.')[-2:], 'roots', len(g), 'leaves', d['nleaves'], 'whole', d['whole'], 'tree', d['tree'], 'boxes', d['boxes'], 'open', len(d['open']), 'parts', len(d['parts']), round(time.time() - t0, 1), 's', flush=True)
