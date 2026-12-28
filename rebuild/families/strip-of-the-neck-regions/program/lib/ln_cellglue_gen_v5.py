#!/usr/bin/env python3

import math
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'ptmlib'))
sys.path.insert(0, HERE)
import ptmc1_base_v1 as B
import ptmc1_rb_v5 as RB5
import ln_cellglue_gen_v2 as G2
import ln_cellglue_gen_v3 as G3

G3.TAGS['OaH'] = 2
G3.THM['OaH'] = 'rawEnc_Oa'
_KMAP = {}
for _part in [x for x in os.environ.get('NL_KINDS', '').split(',') if x.strip()]:
    _k, _v = _part.split(':')
    _KMAP[_k.strip()] = _v.strip()
_kmod_v3 = G3.kmod

def kmod5(mod):
    full = sorted((k for k in _KMAP if mod.startswith(k)), key=len, reverse=True)
    return _KMAP[full[0]] if full else _kmod_v3(mod)

G3.kmod = kmod5

def write_b_modules(lroot, used, rd_of):

    os.makedirs(os.path.join(lroot, 'NECK1', 'CellB'), exist_ok=True)
    nw = 0
    for mod in sorted(used):
        path = os.path.join(lroot, 'NECK1', 'CellB', '%sB.lean' % G3.short(mod))
        if os.path.exists(path):
            continue
        km = kmod5(mod)
        L = ['import NECK1.CellGlueV3', 'import %s' % mod, 'import %s' % km, '', 'set_option maxRecDepth 100000', '',
             '/-! # NECK1.CellB.%sB (neckLean1; gen/ln_cellglue_gen_v5.py, v3 form): record data and recB facts of leaf %s -/'
             % (G3.short(mod), mod), '', 'namespace NECK1.CellB.%sB' % G3.short(mod), '', 'open PTM PTMCore1 NECK1.CellGlue3 %s' % km,
             '']
        for iF in sorted(used[mod], key=int):
            t, Fb, Ub, ch, j = rd_of(mod, iF)
            fs = ', '.join('(%d, %d, %d)' % x for x in Fb)
            L.append('def rd_%s : RD := ⟨%d, [%s], (%d, %d, %d)⟩' % (iF, t, fs, Ub[0], Ub[1], Ub[2]))
            L.append('theorem b_%s : recB %s (KT.getD (%s.TS.getD %s default).kind default) (decTubeS %s (%s.TS.getD %s default)) '
                     '(decTubeS %s (%s.TS.getD %s default)) rd_%s = true := by decide +kernel'
                     % (iF, LAY, mod, iF, LAY, mod, j, LAY, mod, iF, iF))
        for k in range(2):
            L.append('theorem mku_%d : (mk %s ((decTubeS %s (%s.TS.getD 0 default)).cen.getD %d (0, 0)).1 ((decTubeS %s (%s.TS.getD 0 '
                     'default)).cen.getD %d (0, 0)).2).2 = true := by decide +kernel' % (k, LAY, LAY, mod, k, LAY, mod, k))
        L += ['', 'end NECK1.CellB.%sB' % G3.short(mod)]
        with open(path, 'w') as f:
            f.write('\n'.join(L) + '\n')
        nw += 1
    print('B modules written %d (of %d leaves)' % (nw, len(used)), flush=True)

SC = 96
LAY = 'NECK1.LAY_n3d9sc96s256'
TAGS = dict(G3.TAGS, HX=6)
KZ = 128
NKEY = 47

def invOK(A):
    return 0 <= A[2] and A[2] * A[2] < A[0] * A[0] + A[1] * A[1]

def invD(A):
    D = A[0] * A[0] + A[1] * A[1] - A[2] * A[2]
    return (A[0] / D, -A[1] / D, A[2] / D)

def invO(A):
    return invD(A) if invOK(A) else None

def rawEnc4(iv, tag, F, U):
    if tag == 6:
        E = G2.dE(iv)
        return [None, None, G2.dmul(E, F[2]), G2.dmul(E, F[3]), invO(G2.dmul(E, F[0]))]
    return G2.kapEnc(iv, tag, F, U)

def chartEnc4(tag, F):
    Fs = [F[k] if k < len(F) else None for k in range(6)]
    return [Fs[m % 6] if m // 6 == tag else None for m in range(42)]

def kapEnc4(iv, tag, F, U):
    return rawEnc4(iv, tag, F, U) + chartEnc4(tag, F)

def toZ(D):

    if D is None:
        return None
    s = 2 ** KZ
    zr, zi = round(D[0] * s), round(D[1] * s)
    t = (abs(D[0] - Fr(zr, s)) + abs(D[1] - Fr(zi, s)) + D[2]) * s
    Z = (zr, zi, math.ceil(t))
    assert D[2] >= 0 and abs(D[0] - Fr(Z[0], s)) + abs(D[1] - Fr(Z[1], s)) + D[2] <= Fr(Z[2], s)
    return Z

def sepZ(A, Bz):
    return A is not None and Bz is not None and \
        (A[2] + Bz[2]) * (A[2] + Bz[2]) < (A[0] - Bz[0]) * (A[0] - Bz[0]) + (A[1] - Bz[1]) * (A[1] - Bz[1])

def sgnZ(m, Bz):
    if Bz is None or not G2.sgnK(m):
        return Bz
    return (-Bz[0], -Bz[1], Bz[2])

def cert_pair(E, F):
    m1 = next((m for m in range(NKEY) if sepZ(E[m], F[m])), None)
    m2 = next((m for m in range(NKEY) if sepZ(E[m], sgnZ(m, F[m]))), None)
    return m1, m2

def zlit(Z):
    return 'none' if Z is None else 'some ⟨%d, %d, %d⟩' % Z

def main():
    args = sys.argv[1:]
    od, ctag, root, lroot = args[:4]
    rest = args[4:]
    base_done = set()
    write_b = False
    b_only = False
    any_count = False
    sumtag = ''
    while rest and rest[0].startswith('--'):
        if rest[0] == '--only-new':
            with open(rest[1]) as f:
                for line in f:
                    if line.startswith('CELL'):
                        w = line.split()
                        base_done.add((w[3], w[5]))
            rest = rest[2:]
        elif rest[0] == '--write-b':
            write_b = True
            rest = rest[1:]
        elif rest[0] == '--b-only':
            b_only = True
            rest = rest[1:]
        elif rest[0] == '--any-count':
            any_count = True
            rest = rest[1:]
        elif rest[0] == '--sumtag':
            sumtag = rest[1]
            rest = rest[2:]
        else:
            raise SystemExit('unknown option ' + rest[0])
    pick = set(int(x) for x in rest)
    ly = B.Lay(3, 9, SC, 256)
    li = {}
    with open(os.path.join(od, '%s_LEAFINDEX.tsv' % ctag)) as f:
        hdr = next(f).rstrip('\n').split('\t')
        col = {h: i for i, h in enumerate(hdr)}
        for line in f:
            w = line.rstrip('\n').split('\t')
            li[(w[col['module']], w[col['i_F']])] = dict(file=w[col['file']], cls=w[col['class']], path=w[col['path']],
                                                         chart=w[col['chart']], j=w[col['j_U']])
    cells = []
    with open(os.path.join(od, '%s_CELLS.tsv' % ctag)) as f:
        for line in f:
            if line.startswith('CELL'):
                w = line.split()
                cells.append([int(w[1]), [int(x) for x in w[3].split(',')], [int(x) for x in w[5].split(',')], int(w[7]), [],
                              (w[3], w[5])])
            else:
                w = line.rstrip('\n').split('\t')
                cells[-1][4].append((w[0], w[2]))
    sel = [c for c in cells if (not pick or c[0] in pick) and (any_count or c[3] == 120) and c[5] not in base_done]
    recidx = G3.load_records(root)
    rdc = {}

    def rd_of(mod, iF):
        key = (mod, iF)
        if key not in rdc:
            m = li[key]
            eU, eF = recidx[(m['file'], m['cls'], m['path'])]
            dU, dF = RB5.dec_tubeS(ly, eU), RB5.dec_tubeS(ly, eF)
            Fb = [G2.base(ly, dF['cen'][k], dF['rad'][k]) for k in range(len(dF['cen']))]
            Ub = G2.base(ly, dU['cen'][0], dU['rad'][0])
            rdc[key] = (TAGS[m['chart']], Fb, Ub, m['chart'], m['j'])
        return rdc[key]

    os.makedirs(os.path.join(lroot, 'NECK1', 'CellG'), exist_ok=True)
    used = {}
    for c in sel:
        for mod, iF in c[4]:
            used.setdefault(mod, set()).add(iF)
    missing_b = [mod for mod in sorted(used) if not os.path.exists(os.path.join(lroot, 'NECK1', 'CellB', '%sB.lean' % G3.short(mod)))]
    if b_only:
        write_b_modules(lroot, used, rd_of)
        return
    if missing_b and not write_b:
        raise SystemExit('missing B modules (use --write-b): %s' % ' '.join(missing_b[:10]))
    if missing_b:
        print('NOTE: --write-b requested for %d missing B modules: run ln_cellglue_gen_v3.py for them' % len(missing_b), flush=True)
        raise SystemExit(2)
    summ = open(os.path.join(od, '%s_CELLG4_SUMMARY%s.tsv' % (ctag, sumtag)), 'w')
    summ.write('cell\tn\tpairs_ok\tused_components\tmodule\tleaves\n')
    for cid, cs, hs, cnt, rows, csig in sel:
        iv = G2.ivOf(cs, hs)
        rds = [rd_of(mod, iF) for mod, iF in rows]
        encs = [kapEnc4(iv, t, [G2.ofBase(*x) for x in Fb], G2.ofBase(*Ub)) for t, Fb, Ub, ch, j in rds]
        ezf = [[toZ(D) for D in E] for E in encs]
        n = len(encs)
        cert = []
        usedc = [set() for _ in range(n)]
        bad = 0
        for i in range(n):
            row = []
            for jj in range(i + 1, n):
                m1, m2 = cert_pair(ezf[i], ezf[jj])
                if m1 is None or m2 is None:
                    bad += 1
                    m1, m2 = m1 or 0, m2 or 0
                row.append((m1, m2))
                usedc[i].update((m1, m2))
                usedc[jj].update((m1, m2))
            cert.append(row)
        ez = [[ezf[i][m] if m in usedc[i] else None for m in range(NKEY)] for i in range(n)]
        for i in range(n):
            while ez[i] and ez[i][-1] is None:
                ez[i].pop()

        g = lambda L, m: L[m] if m < len(L) else None
        for i in range(n):
            for k, (m1, m2) in enumerate(cert[i]):
                jj = i + 1 + k
                if not (sepZ(g(ez[i], m1), g(ez[jj], m1)) and sepZ(g(ez[i], m2), sgnZ(m2, g(ez[jj], m2)))):
                    bad += 1
        leaves = sorted(set(m for m, _ in rows))
        modname = 'NECK1.CellG.%s%dG' % (ctag, cid)
        nused = sum(len(u) for u in usedc)
        summ.write('%d\t%d\t%s\t%d\t%s\t%s\n' % (cid, n, bad == 0, nused, modname, ','.join(G3.short(m) for m in leaves)))
        if bad:
            print('CELL %d: %d certificate failures: NOT emitted' % (cid, bad), flush=True)
            continue
        L = ['import NECK1.CellGlueV4', 'import NECK1.CellR.%s%dR' % (ctag, cid)]
        L += ['import NECK1.CellB.%sB' % G3.short(m) for m in leaves]
        L += ['', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 4000000', '',
              '/-! # %s (neckLean1; gen/ln_cellglue_gen_v4.py): cross-leaf hTdisj of cell %d (%d records; CellGlueV4 integer discs '
              '+ pair certificate) -/' % (modname, cid, n), '',
              'namespace %s' % modname, '',
              'open PTM PTMCore1 NECK1.CellGlue3 NECK1.CellGlue4 NECK1.CellR.%s%dR' % (ctag, cid), '',
              'noncomputable def iv : CIv := ivOf CSc HSc', 'theorem hivb : ivB iv = true := by decide +kernel',
              'theorem hiv : ∀ P, inBase P → IvMem iv P := fun P hP => ivMem_of_cellBase (by decide) hP', '']
        rdn = ['NECK1.CellB.%sB.rd_%s' % (G3.short(m), iF) for m, iF in rows]
        for k, ((mod, iF), (t, Fb, Ub, ch, j)) in enumerate(zip(rows, rds)):
            rd = rdn[k]
            bb = 'NECK1.CellB.%sB.b_%s' % (G3.short(mod), iF)
            if ch == 'HX':
                raw = 'rawEnc4_HX hL rec_%d rfl %s.box_ok hD_%d iv hiv %s rfl %s' % (k, mod, k, rd, bb)
            elif ch == 'HR':
                raw = 'rawEnc4_old rec_%d iv %s (by decide) (rawEnc_HR hL rec_%d rfl %s.box_ok hD_%d iv %s rfl %s)' % (
                    k, rd, k, mod, k, rd, bb)
            else:
                raw = 'rawEnc4_old rec_%d iv %s (by decide) (%s hL rec_%d rfl %s.box_ok hD_%d iv hivb hiv %s rfl %s)' % (
                    k, rd, G3.THM[ch], k, mod, k, rd, bb)
            L.append('theorem e_%d : RecEnc4 rec_%d (kapEnc4 %s.SC iv %s) :=' % (k, k, LAY, rd))
            L.append('  recEnc4_of hL rec_%d %s.box_ok hD_%d iv %s rfl %s (%s)' % (k, mod, k, rd, bb, raw))
            L.append('def ez_%d : List (Option DZ) := [%s]' % (k, ', '.join(zlit(Z) for Z in ez[k])))
            L.append('theorem z_%d : RecEncZ rec_%d ez_%d := recEncZ_of e_%d (by decide +kernel)' % (k, k, k, k))
        L.append('')
        L.append('def EZs : List (List (Option DZ)) := [%s]' % ', '.join('ez_%d' % k for k in range(n)))
        chain = '.nil'
        for k in reversed(range(n)):
            chain = '.cons z_%d (%s)' % (k, chain) if k < n - 1 else '.cons z_%d .nil' % k
        L += ['theorem hencZ : List.Forall₂ RecEncZ recs EZs :=', '  ' + chain, '']
        L.append('def cert : List (List (ℕ × ℕ)) := [%s]' % ', '.join(
            '[%s]' % ', '.join('(%d, %d)' % c for c in row) for row in cert))
        L += ['theorem hcert : certChk EZs cert = true := by decide +kernel', '',
              '/-- the cell\'s `hTdisj` in `NECK1H.Cell.pieceOfRecs2` form -/',
              'theorem hTdisj : ∀ P, inBase P → ∀ (i j : Fin recs.length), i ≠ j → ∀ (u2 u3 : ℂ) (X : D3Mult.D3Inst.D3Sol),',
              '    (recs.get i).memT P ((recs.get i).kind.zOf P u2 u3 X) →',
              '      ¬ (recs.get j).memT P ((recs.get j).kind.zOf P u2 u3 X) ∧',
              '        ¬ (recs.get j).memT P ((recs.get j).kind.zOf P u2 u3 (D3Mult.D3Inst.negC X)) :=',
              '  hTdisj_of_encsZ recs EZs cert (by rfl) (forall_get_of_forall₂ hencZ []) hcert', '',
              'end %s' % modname, '', '#print axioms %s.hTdisj' % modname]
        with open(os.path.join(lroot, 'NECK1', 'CellG', '%s%dG.lean' % (ctag, cid)), 'w') as f:
            f.write('\n'.join(L) + '\n')
        print('CELL %d: %d records, %d used components, emitted %s (%d leaves)' % (cid, n, nused, modname, len(leaves)), flush=True)
    summ.close()
    print('cells selected %d' % len(sel), flush=True)

if __name__ == '__main__':
    main()
