#!/usr/bin/env python3
"""gen_nd.py JOBS.tsv RESULT.tsv SIDES MOD OUTDIR STAT OPEN : Lean text for open leaf sides of corner roots closed by the kill node (F2NG.killFacts_partS / partX), package F2NK.
JOBS: root, chart, residue (ONE | TWO.two | TWO.three | NODE.two | NODE.three), theorem, module, open S (k:leafmodule:index, comma list), open N (same).
RESULT: rows of the engine r6p9 (pp=1, verb=2) for these roots (several files: comma list; the first closed row of a side counts). SIDES: its input (boxes at 2^80).
STAT: one line per root; OPEN: one line per side that stays open."""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ruls_u0a as RU
from collections import Counter
SC = 1 << 80
CH = {'m1nco0': ('4', 'two'), 'm3nco0': ('4', 'three'), 'm1nco0e': ('4', 'two'), 'm3nco0e': ('4', 'three'), 'm1nco1rB': ('6', 'two'), 'm3nco1rB': ('6', 'three')}

def chE(tag): return '(g4 VL.V%s)' % tag if CH[tag][0] == '4' else '(g6 VL.V%s WGL1.NF.Ch.%s.aA0)' % (tag, tag)
def hV(tag):
    k, p = CH[tag]
    return '(h%s (p := .%s) (fun _ => vl_%s) rfl%s (tl%s (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl) (by exact fun _ h => h.1) (fun _ => rfl) (fun _ => rfl))' % (k, p, tag, '' if k == '4' else ' rfl', k)

def ytxt(n):
    P = 0
    for i, x in enumerate(n):
        f = x * 65536 + (1 << 79)
        assert 0 <= f < 1 << 80, 'Y'
        P |= f << (80 * i)
    return '0x%x' % P

def ptree(z, lo, hi, eU, cnt):
    """part tree -> Lean text of F2NG.PT"""
    def go(i, lo, hi):
        if z[i] == 'C':
            a, c = int(z[i + 1]), int(z[i + 2]); h1, l2 = list(hi), list(lo); h1[a] = c; l2[a] = c
            s, j = go(i + 3, lo, h1); t, j = go(j, l2, hi); return '(.cut %d (%d) %s %s)' % (a, c, s, t), j
        assert z[i] == 'P', z[i]
        Y = [int(x) for x in z[i + 1:i + 73]]; i += 73; a = [int(x) for x in z[i:i + 244]]; i += 244; assert z[i] == '|'; b = [int(x) for x in z[i + 1:i + 37]]; i += 37
        j = i                                                                       # end of the tree of the part: next C / P or the end
        while j < len(z) and z[j] not in ('C', 'P'): j += 1
        tk = z[i:j]; l1, h1 = [lo[0], SC, lo[2]], [hi[0], SC, hi[2]]; tub = 't' in tk; txt, c = tree2(tk, lo, hi, eU, tub); cnt.update(c); cnt['part'] += 1
        if not tub: return '(.own %s)' % txt, j
        if max(b) >= 2 ** 44 or min(b) < 0 or max(abs(x) for x in a[4:]) >= 2 ** 47: raise RU.Unread('tube data')
        P = sum((n + 2 ** 47) << (48 * k) for k, n in enumerate(a[4:]))
        return '(.prt %s ⟨0x%x, %d, %d, %d, %d, 0x%x⟩ %s)' % (ytxt(Y), P, *a[:4], sum(n << (44 * k) for k, n in enumerate(b)), txt), j
    s, j = go(0, list(lo), list(hi)); assert j == len(z), 'tokens left'; return s

_rng = RU.rng
def rng1(lo, hi, eU): return _rng([lo[0], SC, lo[2]], [hi[0], SC, hi[2]], eU)       # r = 1 in the corner charts
RU.rng = rng1
def tree2(tk, lo, hi, eU, tub): return RU.tree(tk, lo, hi, eU, tub=tub)

def main():
    jobs, res, sides, mod, od, stat, opn = sys.argv[1:8]; t0 = time.time(); J = [ln.rstrip('\n').split('\t') for ln in open(jobs) if ln.strip()]; roots = {j[0] for j in J}; R, B = {}, {}
    for fn in res.split(','):
        for ln in open(fn):
            w = ln.rstrip('\n').split('\t')
            if w[0] in roots and int(w[4]) > 0 and (w[0], int(w[3]), w[2]) not in R: R[(w[0], int(w[3]), w[2])] = w
    for ln in open(sides):
        w = ln.split()
        if w[0] in roots: B[(w[0], int(w[3]), w[2])] = ([int(x) for x in w[-6:-3]], [int(x) for x in w[-3:]])
    out, imps, st, op = [], set(), [], []
    for ri, j in enumerate(J):
        rm, tag, rk, thm, tmod, oS, oN = j; L = {'S': [x.split(':') for x in oS.split(',') if x], 'N': [x.split(':') for x in oN.split(',') if x]}; k4, p = CH[tag]; eU = 3 if k4 == '4' else 2
        ent, cnt, left, cost = {'S': [], 'X': []}, Counter(), {'S': [], 'N': []}, 0.0
        for s in 'SN':
            for k, m, i in L[s]:
                w = R.get((rm, int(k), s))
                if w is None: left[s].append(k); op.append((rm, tag, k, m, i, s, 'open')); continue
                lo, hi = B[(rm, int(k), s)]
                try:
                    tk = w[-1].split(); kd = 'S' if lo[2] >= 0 else 'X'
                    if kd == 'X' and 'p' in tk: raise RU.Unread('program box over x2 < 0')
                    txt = ptree(tk, lo, hi, eU, cnt)
                except (RU.Unread, AssertionError) as e: left[s].append(k); op.append((rm, tag, k, m, i, s, 'unread %s' % e)); continue
                ent[kd].append((k, m, i, s, txt)); cost += float(w[-3][2:]) if w[-3].startswith('K=') else 0
        n = len(ent['S']) + len(ent['X'])
        if not n: st.append((rm, tag, 'NONE', 0, 0, len(L['S']), len(L['N']), len(left['S']), len(left['N']), rk, thm)); continue
        ns = 'R%d' % ri; h0 = {'O': '(killFacts_toNode .%s (killFacts_two .%s %s))' % (p, p, thm), 'T': '(killFacts_toNode .%s %s)' % (p, thm), 'N': thm}[rk[0]]; ff = '(ffOf%% %s.cf %s)' % (rm, (L['S'] + L['N'])[0][0])
        out.append('/-- %s (%s, open before: S %d, N %d; now S %d, N %d; %s) -/' % (rm, tag, len(L['S']), len(L['N']), len(left['S']), len(left['N']), ' '.join('%s %d' % x for x in sorted(cnt.items()))))
        cur = {'S': [x[0] for x in L['S']], 'N': [x[0] for x in L['N']]}; nm = 0
        last = 'X' if ent['X'] else 'S'
        for kd in 'SX':
            E = ent[kd]
            if not E: continue
            rt, T, fn = ('F2NG.RT', 'fun sg => rulGS arK pt5 %s sg (clsP .%s)' % (chE(tag), p), 'killFacts_partS arK pt5 (tl%s (fun _ => rfl) (fun _ => rfl))' % k4) if kd == 'S' else ('F2NG.RX', 'fun sg => rulG pt5 %s sg (clsP .%s)' % (chE(tag), p), 'killFacts_partX pt5')
            nms = []
            for k, m, i, s, txt in E:
                d = '%s.D%d' % (ns, nm); nm += 1; nms.append(d); imps.add(m)
                out += ['noncomputable def %s : List (NP %s) := [⟨%s, %s.Ws.getD %s 0, %s.Ps.getD %s 0, %s, %s⟩]' % (d, rt, k, m, i, m, i, 'true' if s == 'S' else 'false', txt),
                        'theorem %s.b : %s.all (npB (%s).eU %s (%s)) = true := by decide +kernel' % (d, d, chE(tag), ff, T)]
            dd, bb = nms[-1], nms[-1] + '.b'
            for d in reversed(nms[:-1]): dd, bb = '(%s ++ %s)' % (d, dd), '(all_app %s.b %s)' % (d, bb)
            cl = {s: {x[0] for x in E if x[3] == s} for s in 'SN'}; cur = {s: [k for k in cur[s] if k not in cl[s]] for s in 'SN'}; tn = '%s.%s' % (ns, 'kill' if kd == last else 'k' + kd)
            out += ['theorem %s : KillFacts (treeImgCP _ (fun _ => chOf%% %s.T) %s.cf %s.cb %s.t) (NodeSets .%s ∪ resFam _ (fun _ => chOf%% %s.T) %s.cf %s.cb (fun k => k ∈ ([%s] : List Nat)) (fun k => k ∈ ([%s] : List Nat))) :=' % (tn, rm, rm, rm, rm, p, rm, rm, rm, ', '.join(cur['S']), ', '.join(cur['N'])),
                    '  %s %s _ _ _ _ _ _ _ _ _ _ _ _ %s.T %s %s %s%s %s (by krfl) (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)' % (fn, hV(tag), rm, h0, ff, dd, ' (by decide +kernel)' if kd == 'S' else '', bb)]
            h0 = tn
        out += ['']; imps.add(rm); imps.add(tmod)
        assert cur['S'] == left['S'] and cur['N'] == left['N'], 'lists'
        st.append((rm, tag, 'OK', n, '%.1f' % cost, len(L['S']), len(L['N']), len(left['S']), len(left['N']), 'NODE.' + p, 'F2NK.%s.%s.kill' % (mod, ns), ','.join(left['S']), ','.join(left['N'])))
    hd = ['import F2NG.ObjV1'] + ['import ' + m for m in sorted(imps)] + ['', 'set_option autoImplicit false', 'set_option exponentiation.threshold 5000', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', 'set_option Elab.async false', '', 'namespace F2NK.%s' % mod,
          'open F2NG F2HD U0AN.G C14HD VCHD HA1.GK HA1.GK.TM2 C143L1 WDL1 WT1L GPH1 RCLOC.EdgeW', '']
    os.makedirs(od, exist_ok=True); ok = [i for i, s in enumerate(st) if s[2] == 'OK']
    open(os.path.join(od, mod + '.lean'), 'w').write('\n'.join(hd + out + ['end F2NK.%s' % mod, ''] + (['#print axioms F2NK.%s.R%d.kill' % (mod, max(ok))] if ok else []) + ['']))
    open(stat, 'w').write(''.join('\t'.join(map(str, (mod, 'R%d' % i) + s)) + '\n' for i, s in enumerate(st)))
    open(opn, 'w').write(''.join('\t'.join(map(str, (mod,) + s)) + '\n' for s in op))
    print(mod, 'roots', len(st), 'emitted', len(ok), 'sides closed', sum(s[3] for s in st), 'left', sum(s[7] + s[8] for s in st), 'kernel s %.0f' % sum(float(s[4]) for s in st), 'sec %.1f' % (time.time() - t0))

if __name__ == '__main__': main()
