#!/usr/bin/env python3
"""tubes rows_emit_v3.py (= v2; the tubes of a pair row may lie in several modules of one curve) MODE(P or Z) ROWS.jsonl[,..] INFO.pkl[,..] OUTSRC TAG NB [SLAB ..]: BOX-SIDE: the rows of rows_v1.py as Lean modules FCPW/Row/<TAG>/<slab><sector>k<lift>x<n>.lean: theorem r<i> (K the kill as a parameter, one hypothesis FCPW.KT / KT3 a tube) : FaceJ.RowN / RowN3 ..
Numbers of a row: for the conjugates, a = floor, b = floor + 1 in units 2^-20 shifted by 2^40, hull over the tubes of the row; rx = reduced root in 2^-64, hull over the tubes and both ends of rho.
OUTSRC/ROWS_<TAG>.tsv : lift, path, rho2 cell, piece, sector, module, theorem, box (6), lo, hi, sm, y (20), rx (4), tubes.   Rows on pair tubes (rows_v2.py, "meet") : theorem r<i> {K J} (h<k> : KTP ..) (j<k> : JTP ..) : FCPW.RowPN .. (word for word FaceJ.RowPN), kind "pair" in the table."""
import sys, os, json, math, pickle, collections
gg = lambda i: math.exp((i - 75) / 25); CC = collections.defaultdict(list); [CC[int(l.split()[0])].append(int(l.split()[1])) for l in open('./cells/tile/need/FACE_CURVE_CELLS_v1.txt') if l.split()]; SM = 31 * 2 ** 59 - 2 ** 34  # noqa: E731
CELL = {a: (int(math.floor(gg(min(v)) * (1 - 1e-9) * 2 ** 64)), int(math.ceil(gg(max(v) + 1) * (1 + 1e-9) * 2 ** 64))) for a, v in CC.items()}      # as in rows_v1.py
MODE, RF, IF, OS, TAG, NB = sys.argv[1:7]; NB = int(NB); SL = sys.argv[7:]; I = {}
for f in IF.split(','): d = pickle.load(open(f, 'rb')); assert not set(d) & set(I); I.update(d)
z = lambda v: str(v) if v >= 0 else '(%d)' % v; KTY = 'ℝ → ℝ → ℝ → ℂ → FCF.R2.Tup → Prop'; T60 = 2 ** 60  # noqa: E731
ctt = lambda t: '(.leaf %d)' % t if isinstance(t, int) else '(.node %d %s %s %s)' % (t[0], z(t[1]), ctt(t[2]), ctt(t[3]))  # noqa: E731


def nums(R, bx):
    """R = rectangles of the tubes of the row (each a list of 6 (c, r, c', r')); -> y (20 numbers), rx (4)"""
    y = []
    for j in range(1, 6): a = min((r[j][0] - r[j][1] + T60) // 2 ** 20 for r in R); b = max((r[j][0] + r[j][1] + T60) // 2 ** 20 for r in R) + 1; c = min((-(r[j][2] + r[j][3]) + T60) // 2 ** 20 for r in R); d = max((-(r[j][2] - r[j][3]) + T60) // 2 ** 20 for r in R) + 1; assert a <= 2 ** 41 and c <= 2 ** 41 and min(a, c) >= 0; y += [a, b, c, d]
    q = [bx[2] ** 2, bx[3] ** 2]; assert q[0] > 0; fl = lambda n, d: n // d; ce = lambda n, d: -((-n) // d); S = 2 ** 152  # noqa: E731
    return y, [min(fl((r[0][0] - r[0][1]) * S, v) for r in R for v in q), max(ce((r[0][0] + r[0][1]) * S, v) for r in R for v in q), min(fl((-(r[0][2] + r[0][3]) - 2 ** 40) * S, v) for r in R for v in q), max(ce((-(r[0][2] - r[0][3]) - 2 ** 40) * S, v) for r in R for v in q)]


G = collections.defaultdict(list); C = collections.Counter(); os.makedirs('%s/FCPW/Row/%s' % (OS, TAG), exist_ok=True); PR = open('%s/PAIRROWS_%s.jsonl' % (OS, TAG), 'x'); MISS = collections.Counter()
for f in RF.split(','):
    for l in open(f):
        d = json.loads(l)
        if SL and not d['lift'].startswith(tuple(SL)): continue
        C[d['kind']] += 1; lh = CELL[d['a']]; assert d['kind'] != 'row' or (d['lo'], d['hi'], d['sm']) == (str(lh[0]), str(lh[1]), str(SM)); d.update(lo=str(lh[0]), hi=str(lh[1]), sm=str(SM))
        if d['kind'] == 'window': G[d['lift']].append(d); continue
        if d['kind'] == 'row':
            if any(t not in I for t in d['tubes']): MISS.update(t for t in d['tubes'] if t not in I); C['tube without a theorem'] += 1; continue
            pq = [I[t][6] for t in d['tubes']]
            if any(pq) and not all(pq): PR.write(l); C['mixed rows left out'] += 1; continue
            if any(pq): d['kind'] = 'pair'; C['pair rows'] += 1
        G[d['lift']].append(d)
print(dict(C), 'tubes without a theorem', len(MISS), list(MISS)[:4], flush=True); T = open('%s/ROWS_%s.tsv' % (OS, TAG), 'x'); T.write('lift\tpath\trho2 cell\tpiece\tsector\tkind\tmodule\ttheorem\tbox t0 t1 (2^-120) r0 r1 u0 u1 (2^-64)\tlo\thi\tsm\ty\trx\ttubes\n'); nm = 0; Z = MODE == 'Z'; RN, KTN, HT, HU, RH, RV = ('RowN3', 'KT3', 'hit3_tube', 'hit3_union', 'rowN3_hit', 'rowN3_void') if Z else ('RowN', 'KT', 'hit_tube', 'hit_union', 'rowN_hit', 'rowN_void')
for L, R in sorted(G.items()):
    R.sort(key=lambda d: (d['path'], d['a'], d['sub'])); W_ = [d for d in R if d['kind'] == 'window']; Q = [d for d in R if d['kind'] != 'window']
    for d in W_: T.write('\t'.join([L, d['path'], str(d['a']), d['sub'], d['sec'], 'window', '-', '-', ' '.join(d['bx']), '-', '-', '-', '-', '-', '-']) + '\n')
    for m in range(0, len(Q), NB):
        MOD = '%sx%d' % (L.replace('_', ''), m // NB); NS = 'FCPW.Row.%s.%s' % (TAG, MOD); im = set(); tb = {}; body = []; q = Q[m:m + NB]
        for i, d in enumerate(q):
            bx = [int(v) for v in d['bx']]; A = 'true' if d['sec'] == 'A' else 'false'; lo, hi, sm = d.get('lo', '0'), d.get('hi', '0'), d.get('sm', '0')
            if d['kind'] == 'void':
                y, rx = [0, 2 ** 60] * 10, [0, 0, 0, 0]; body += ['theorem r%d {K : %s} : FaceJ.%s %s K %s %s %s ⟨⟨%s⟩, %s⟩ ⟨%s⟩ := %s (by decide +kernel)' % (i, KTY, RN, A, d['lo'], d['hi'], d['sm'], ', '.join(map(str, bx)), ', '.join(map(str, y)), ', '.join(z(v) for v in rx), RV), '']; tubes = []
            else:
                tubes = d['tubes']; J = []
                for t in tubes:
                    if t not in tb: tb[t] = len(tb)
                    im.add(I[t][0]); J.append(tb[t])
                y, rx = nums([I[t][5] for t in tubes], bx); H = [int(v) for v in d['H']]; pc = [(H[2 * k] + H[2 * k + 1]) // 2 for k in range(3)]; h = [H[2 * k + 1] - pc[k] for k in range(3)]; F = I[tubes[0]][2]; tr = d['tree']
                n = 'all_nil'; pr = d['kind'] == 'pair'; HT_, HU_, RH_, RN_ = ('hitP_tube', 'hitP_union', 'rowPN_hit', 'FCPW.RowPN') if pr else (HT, HU, RH, 'FaceJ.' + RN)
                for k, j in reversed(list(enumerate(J))): n = ('(all_cons (%s rfl rfl rfl %s.%s_tube (by decide +kernel) h%d j%d) %s)' % (HT_, I[tubes[k]][0], I[tubes[k]][1], k, k, n)) if pr else '(all_cons (%s rfl %s.%s_tube (by decide +kernel) h%d) %s)' % (HT_, I[tubes[k]][0], I[tubes[k]][1], k, n)
                body += ['theorem r%d {K%s : %s} %s :' % (i, ' J' if pr else '', KTY, ' '.join('(h%d : k%d %s K)%s' % (k, j, A, ' (j%d : i%d %s J)' % (k, j, A) if pr else '') for k, j in enumerate(J))), '    %s %s K%s %s %s %s ⟨⟨%s⟩, %s⟩ ⟨%s⟩ :=' % (RN_, A, ' J' if pr else '', lo, hi, sm, ', '.join(map(str, bx)), ', '.join(map(str, y)), ', '.join(z(v) for v in rx)),
                         '  %s (H := ([%s], [%s])) (by decide +kernel) (%s (T := %s) (L := [%s])' % (RH_, ', '.join(z(v) for v in pc), ', '.join(map(str, h)), HU_, ctt(tr), ', '.join('(%s.%s_pc, %s.%s_h)' % (I[t][0], I[t][1], I[t][0], I[t][1]) for t in tubes)), '    %s (by decide +kernel))' % n, '']
            T.write('\t'.join([L, d['path'], str(d['a']), d['sub'], d['sec'], d['kind'], NS, 'r%d' % i, ' '.join(d['bx']), d.get('lo', '-'), d.get('hi', '-'), d.get('sm', '-'), ' '.join(map(str, y)), ' '.join(map(str, rx)), ' '.join(tubes)]) + '\n')
        head = ['import FCPW.PairV1'] + ['import ' + x for x in sorted(im)] + ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option Elab.async false', '', '/-! tubes pole2/py/rows_emit_v1.py: rows of the count for the lift %s, tubes of the %s chart -/' % (L, 'third' if Z else 'second'), '', 'namespace ' + NS, '', 'open FCPW', '']
        for t, j in tb.items():
            M_, c, F, KR, KC, _, pr, me = I[t]; KR, KC = (x if '.' in x else 'MixTMKits5.' + x for x in (KR, KC)); da = '%s %s %s.%s_pc %s.%s_h %s.%s_rR %s.%s_rI %s.%s_X' % ((KR, KC) + (M_, c) * 5); head += ['/-- tube %s -/' % t]
            if pr: im.add(me); head += ['abbrev k%d (A : Bool) (K : %s) : Prop := KTP %s.rc %s.ra %s.rb %s.vcm %s A K' % (j, KTY, F, F, F, me, da), 'abbrev i%d (A : Bool) (J : %s) : Prop := JTP %s.rc %s.ra %s.rb %s.vcm %s.prog2 %s.out2 %s A J' % (j, KTY, F, F, F, me, me, me, da)]
            else: head += ['abbrev k%d (A : Bool) (K : %s) : Prop := %s %s.rc %s.ra %s.rb %s A K' % (j, KTY, KTN, F, F, F, da)]
        open('%s/FCPW/Row/%s/%s.lean' % (OS, TAG, MOD), 'x').write('\n'.join(head + [''] + body + ['end ' + NS, ''] + ['#print axioms %s.r%d' % (NS, i) for i in range(len(q))] + [''])); nm += 1; C['rows written'] += len(q)
print('modules', nm, dict(C))
