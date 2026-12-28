#!/usr/bin/env python3
"""fz_conv_v5.py SRC NP LIST.. Lz/Hz, Ltz/Htz; cells: Lo/Ho, Lk/Hk; two zeros: Lp/Hp, Lt/Ht, Lq/Hq) -> the cheap checks of FZLT.BoxV3 (one Bool per box), and one-point joins FWSG.Z.jnZ -> FZLT.Jo.jnG.
SRC = source folder (FWSG/..).  LIST.. = module lists "module stage": the light certificate modules L.. are taken out of them (their data go into the held modules H.., which keep names, namespaces and the names of all theorems).

The form of every box is chosen by the float twin fz_float_v5.py; the maker's inner radii stay, so nothing else changes.  A box that no form passes stays in the old form (printed OLD).  Old files go to SRC/../unmerged_fz.
the twin knows the size limits of the kernel test (norm of every factor);"""
import sys, os, re, ast, multiprocessing as mp, collections
sys.set_int_max_str_digits(0); HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE]
import numpy as np, fz_float_v5 as FL
TH = {'FWSG.Z.cell_factsZ': ('cellZ3', 10, 1), 'FWSG.K.cell_factsK': ('cellK3', 10, 1), 'FWSG.K.box_factsZ': ('factsZ3', 10, 0), 'FWSG.K.box_factsK': ('factsK3', 10, 0), 'FWSG.K.box_facts2': ('factsQ3', 20, 0), 'FWSG.K.pair_facts': ('factsPP3', 20, 2)}
CH = {}
def lit(t, name): m = re.search(r'noncomputable def %s : [^\n]*? := (.*)\n' % name, t); return ast.literal_eval(m.group(1).replace('nat_lit ', '')) if m else None
def chart(F, Q, N, ne):
    k = (Q, ne)
    if k not in CH: P, O = FL.prog2(open(F + Q + 'J.lean').read()); CH[k] = (P, O) + (FL.full(*FL.body_of(open(F + Q + 'K.lean').read()), N + ne) if ne else (None, None))
    return CH[k]
def job(a):
    F, lm, hm = a; L = open(F + lm[5:] + '.lean').read(); H = open(F + hm[5:] + '.lean').read(); rep, new = [], []
    G = collections.defaultdict(list); D = {}
    for m in re.finditer(r'namespace FWSG\.D\.(\S+)\n(.*?)\nend FWSG\.D\.\1\n', L, re.S):
        s, t = m.group(1), m.group(2) + '\n'; u = re.search(r'  (FWSG\.[ZK]\.\w+)((?: \(\w+ := [^)]*\))*) FWSG\.(\S+)\.ch D\.%s\.ok((?: \(by decide \+kernel\))+)' % re.escape(s), H)
        if 'certOKF' not in t or not u or u.group(1) not in TH: new.append([s, t]); rep.append((s, 'OLD', 0., 0.)); continue
        pc = lit(t, 'pcs'); D[s] = (t, u, dict(ci=[p[0][1] for p in pc], hi=[p[1][1] for p in pc], cen_st=lit(t, 'cenSt'), Y_st=lit(t, 'ySt'), radN=lit(t, 'radN'), rinN=lit(t, 'rinN'))); G[(u.group(1), u.group(3))].append(s); new.append([s, None])
    R = {}
    for (th, Q), ss in G.items():
        nm, N, ne = TH[th]; P, O, KP, KO = chart(F, Q, N, ne); psi = None
        if ne: psi = [[FL.dec(x[0][0], 165) for x in ([lit(D[s][0], 'ps')] if ne == 1 else lit(D[s][0], 'xs'))] for s in ss]
        for s, r in zip(ss, FL.choose(P, O, KP, KO, N, [D[s][2] for s in ss], 'rin', psi)): R[s] = r
    for q in new:
        s = q[0]
        if q[1] is not None: continue
        t, u, C = D[s]; r = R[s]; nm, N, ne = TH[u.group(1)]
        if r['nrm'] is None or (ne and r['kill'] >= 1): q[1] = t; rep.append((s, 'OLD', r['val'], r.get('kill', 0.))); continue
        t2 = re.sub(r'theorem ok : certOKF [^\n]*\n?', '', t).rstrip('\n'); x = {0: '', 1: ' (ps := D.%s.ps) (cs := D.%s.cs)' % (s, s), 2: ' (xs := D.%s.xs) (cs := D.%s.cs)' % (s, s)}[ne]
        if ne: t2 += '\nnoncomputable def cs : List (Int × Int) := [%s]' % ', '.join('((%d), (%d))' % c for c in r['cs'])
        q[1] = t2 + '\n'; nm = 'E.' + nm[:-1] + '4' if r.get('wide') else nm; H = H.replace(u.group(0), '  FZLT.%s (ySt := D.%s.ySt)%s FWSG.%s.ch %s%s %s %d (by decide +kernel)' % (nm, s, x, u.group(3), FL.YN(r), ' FZLT.kit%d' % r['km2'] if ne else '', 'true' if r['nrm'] else 'false', r['kz']))
        rep.append((s, '%s%s%d/%d/%d' % ('w' if r.get('wide') else '', 'n' if r['nrm'] else 'e', r['km'], r['ty'], r['kz']) + ('/%d' % r['km2'] if ne else ''), r['val'], r.get('kill', 0.)))
    imp = [x for x in re.findall(r'^import (\S+)$', H, re.M) if x != lm]; li = [x for x in re.findall(r'^import (\S+)$', L, re.M) if x not in imp]; body = re.sub(r'^import \S+\n', '', H, flags=re.M).lstrip('\n')
    out = ''.join('import %s\n' % x for x in ['FZLT.KitsV1', 'FZLT.BoxV3'] + (['FZLT.BoxV4'] if any(q[1].startswith('w') for q in rep) else []) + li + imp) + '\nset_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\nsection\nopen MixTM5 MixTMKitsW192 PKL PKL.Fast\n\n' + '\n'.join('namespace FWSG.D.%s\n%send FWSG.D.%s\n' % (s, t, s) for s, t in new) + '\nend\n\n' + body
    return lm, hm, out, rep
def main(SRC, NP, LS):
    F = SRC + '/FWSG/'; mods = []
    for f in LS: mods += [l.split()[0] for l in open(f) if len(l.split()) >= 2 and l[0] != '#']
    mods = list(dict.fromkeys(mods)); P = lambda m: SRC + '/' + m.replace('.', '/') + '.lean'; PRS = [(F, m, m.replace('FWSG.L', 'FWSG.H', 1)) for m in mods if re.match(r'FWSG\.L[a-z]+', m) and os.path.exists(P(m)) and os.path.exists(P(m.replace('FWSG.L', 'FWSG.H', 1))) and 'certOKF' in open(P(m)).read()]
    with mp.get_context('fork').Pool(NP) as PO: R = PO.map(job, PRS, chunksize=1)
    un = SRC + '/../unmerged_fz'; os.makedirs(un, exist_ok=True); drop = {r[0] for r in R}; C = collections.Counter(); nj = 0
    for lm, hm, out, rep in R:
        for m in (lm, hm): os.replace(P(m), un + '/' + m + '.lean')
        open(P(hm), 'w').write(out)
        for q in rep: print('%s\t%s\t%s\t%.3f\t%.3f' % ((hm,) + q)); C[q[1]] += 1
    for m in mods:   # one-point joins
        if m in drop or not os.path.exists(P(m)): continue
        t = open(P(m)).read()
        if 'FWSG.Z.jnZ' not in t: continue
        t, n = re.subn(r'FWSG\.Z\.jnZ (\S+ \S+ \S+ \([^)]*\)) \(by decide \+kernel\) \(by decide \+kernel\)', r'FZLT.Jo.jnG \1 (by decide +kernel)', t); nj += n
        if n: os.replace(P(m), un + '/' + m + '.lean'); open(P(m), 'w').write('import FZLT.JoinV2\n' + t)
    for f in LS:
        l = open(f).read().split('\n'); open(f, 'w').write('\n'.join(x for x in l if not x.split() or x.split()[0] not in drop))
    print('boxes %d in %d modules, old form %d, joins %d; forms %s' % (sum(C.values()), len(R), C['OLD'], nj, dict(C.most_common(12))))
if __name__ == '__main__': main(sys.argv[1], int(sys.argv[2]), sys.argv[3:])
