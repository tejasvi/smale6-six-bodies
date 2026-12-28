#!/usr/bin/env python3
"""tri_conv_flat_v1.py SRC NP CHARTDIR LIST.. = tri_conv_v1.py for the flat chart: modules FWSW.Lt / Ht of flat_tri_v1.py, charts FWSW.CFT<J> from CHARTDIR, library FZT3W.BoxT1) :: tri_conv_v1.py SRC NP LIST.. input 33b, region A1):
SRC = source folder (FWSG/..).  LIST.. = module lists "module stage": the modules Lr.. are taken out of them, their data go into Hr.., which keep names, namespaces and the names and statements of all theorems.
the inner radii stay. A box that no form passes stays in the old form (printed OLD) together with its Lr module. Old files go to SRC/../unmerged_tri.
Needs FWZPIN = folder with fz_float_v5.py (zenv/zpin)."""
import sys, os, re, ast, types, multiprocessing as mp, collections, time
sys.set_int_max_str_digits(0); HERE = os.path.dirname(os.path.abspath(__file__)); PIN = os.environ.get('FWZPIN', HERE); sys.path[:0] = [PIN]
import numpy as np
def twin():   # the float twin with its wide form also for thirty unknowns
    t = open(PIN + '/fz_float_v5.py').read(); a = '& (N == 20)'; assert t.count(a) == 1; m = types.ModuleType('tri_float'); m.__file__ = PIN + '/fz_float_v5.py'; exec(compile(t.replace(a, '& (N >= 20)'), 'tri_float', 'exec'), m.__dict__); return m
FL = twin(); CH = {}
def lit(t, name): m = re.search(r'noncomputable def %s : [^\n]*? := (.*)\n' % name, t); return ast.literal_eval(m.group(1).replace('nat_lit ', ''))
def chart(F, Q):
    if Q not in CH: P, O = FL.prog2(open(CDIR + Q + 'J.lean').read()); CH[Q] = (P, O) + FL.full(*FL.body_of(open(CDIR + Q + 'K.lean').read()), 33)
    return CH[Q]
CALL = r'  FWT3W\.tri_facts \(xs := D\.%s\.xs\) \(posCs := posCs\) \(FWSW\.(CFT\d)\.ch (FWSW\.T\d\d\d\.C)\) D\.%s\.ok((?: \(by decide \+kernel\))+)'
def job(a):
    F, lm, hm = a; t0 = time.time(); L = open(F + lm[5:] + '.lean').read(); H = open(F + hm[5:] + '.lean').read(); new, rep, D, G = [], [], {}, collections.defaultdict(list)
    for m in re.finditer(r'namespace FWSW\.D\.(\S+)\n(.*?)\nend FWSW\.D\.\1\n', L, re.S):
        s, t = m.group(1), m.group(2) + '\n'; u = re.search(CALL % (re.escape(s), re.escape(s)), H)
        if 'certOKF' not in t or not u: return lm, hm, None, [(s, 'OLD, call not read', 9., 9., 0)]
        pc = lit(t, 'pcs'); D[s] = (t, u, dict(ci=[p[0][1] for p in pc], hi=[p[1][1] for p in pc], cen_st=lit(t, 'cenSt'), Y_st=lit(t, 'ySt'), radN=lit(t, 'radN'), rinN=lit(t, 'rinN'))); G[u.group(1)].append(s)
    for Q, ss in G.items():
        P, O, KP, KO = chart(F, Q); psi = [[FL.dec(x[0][0], 165) for x in lit(D[s][0], 'xs')] for s in ss]
        for s, r in zip(ss, FL.choose(P, O, KP, KO, 30, [D[s][2] for s in ss], 'rin', psi)):
            t, u, _ = D[s]
            if r['nrm'] is None or r['kill'] >= 1: return lm, hm, None, [(s, 'OLD', r['val'], r.get('kill', 9.), time.time() - t0)]
            t2 = re.sub(r'theorem ok : certOKF [^\n]*\n?', '', t).rstrip('\n') + '\nnoncomputable def cs : List (Int × Int) := [%s]' % ', '.join('((%d), (%d))' % c for c in r['cs']); new.append((s, t2 + '\n'))
            H = H.replace(u.group(0), '  FZT3W.%sfactsT3 (ySt := D.%s.ySt) (xs := D.%s.xs) (cs := D.%s.cs) (FWSW.%s.ch %s) %s FZLT.kit%d %s %d (by decide +kernel)' % ('E.' if r.get('wide') else '', s, s, s, u.group(1), u.group(2), FL.YN(r), r['km2'], 'true' if r['nrm'] else 'false', r['kz']))
            H = re.sub(r'(namespace FWSW\.C\.%s\n.*?)noncomputable def posCs : [^\n]*\n' % re.escape(s), r'\1', H, count=1, flags=re.S)
            rep.append((s, '%s%s%d/%d/%d/%d' % ('w' if r.get('wide') else '', 'n' if r['nrm'] else 'e', r['km'], r['ty'], r['kz'], r['km2']), r['val'], r['kill'], time.time() - t0))
    imp = [x for x in re.findall(r'^import (\S+)$', H, re.M) if x != lm]; li = [x for x in re.findall(r'^import (\S+)$', L, re.M) if x not in imp]; body = re.sub(r'^import \S+\n', '', H, flags=re.M).lstrip('\n')
    out = ''.join('import %s\n' % x for x in ['FZLT.KitsV1', 'FZT3W.BoxT1'] + li + imp) + '\nset_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\nsection\nopen MixTM5 MixTMKitsW192 PKL PKL.Fast\n\n' + '\n'.join('namespace FWSW.D.%s\n%send FWSW.D.%s\n' % (s, t, s) for s, t in new) + '\nend\n\n' + body
    return lm, hm, out, rep
def main(SRC, NP, LS):
    F = SRC + '/FWSW/'; mods = []
    for f in LS: mods += [l.split()[0] for l in open(f) if len(l.split()) >= 2 and l[0] != '#']
    mods = list(dict.fromkeys(mods)); P = lambda m: SRC + '/' + m.replace('.', '/') + '.lean'; hr = lambda m: m.replace('FWSW.Lt', 'FWSW.Ht', 1); PRS = [(F, m, hr(m)) for m in mods if m.startswith('FWSW.Lt') and os.path.exists(P(m)) and os.path.exists(P(hr(m))) and 'certOKF' in open(P(m)).read()]
    with mp.get_context('fork').Pool(NP) as PO: R = PO.map(job, PRS, chunksize=1)
    un = SRC + '/../unmerged_tri'; os.makedirs(un, exist_ok=True); drop, C = set(), collections.Counter()
    for lm, hm, out, rep in R:
        for q in rep: print('%s\t%s\t%s\t%.3f\t%.3f\t%.0f s' % ((hm,) + q)); C[q[1]] += 1
        if out is None: continue
        for m in (lm, hm): os.replace(P(m), un + '/' + m + '.lean')
        open(P(hm), 'w').write(out); drop.add(lm)
    for f in LS:
        l = open(f).read().split('\n'); open(f, 'w').write('\n'.join(x for x in l if not x.split() or x.split()[0] not in drop))
    print('three-zero boxes %d in %d modules, old form %d; forms %s' % (sum(C.values()), len(R), sum(v for k, v in C.items() if k.startswith('OLD')), dict(C.most_common(12))))
if __name__ == '__main__': CDIR = os.path.abspath(sys.argv[3]) + '/'; main(sys.argv[1], int(sys.argv[2]), sys.argv[4:])
