import gzip
import json
import os
import sys
import time
ARGV = list(sys.argv)
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import n1piece_v2 as NP
sys.argv = ARGV
P = NP.P
SC, K = (P.SC, P.K)
MARGIN = 4

def u_rows(rq):
    tau, S3, HB, M2B, TB = P.sigma_tau()

    def sig_u(i):
        if i == 0:
            return S3
        if i == 1:
            return M2B
        if i == 10:
            return TB
        if i in (2, 3):
            return ('var', i + 1)
        return ('cst', 0, 0)
    FU = [P.subst(P.atoms_rq(P.tup(rq['trees']['RQ_L_PM_%s' % r]), 'L'), sig_u) for r in ('A', 'B')]
    SU = [[P.GA.slope3(FU[i], K + j, K + 2) for j in range(2)] for i in range(2)]
    return (FU, SU)

def need_rect(U, j, im, lo, hi):
    cu, lu, _ = NP.aff(U, j, im)
    return max(abs(lo - cu), abs(hi - cu)) + NP.arad(U['k'], U['h'], lu, 0) + MARGIN

def rect_in(U, j, im, lo, hi):
    cu, lu, e = NP.aff(U, j, im)
    return max(abs(lo - cu), abs(hi - cu)) + NP.arad(U['k'], U['h'], lu, 0) <= e

def main():
    IN, PART, NPARTS, OUT, RT = (ARGV[1], int(ARGV[2]), int(ARGV[3]), ARGV[4], ARGV[5])
    os.makedirs(OUT, exist_ok=True)
    rects = {}
    for ln in open(RT):
        f = ln.rstrip('\n').split('\t')
        if len(f) == 10:
            v = [int(x) for x in f[2:]]
            assert f[0] not in rects, 'duplicate rect row %s' % f[0]
            rects[f[0]] = (f[1], [v[0:4], v[4:8]])
    rq = json.load(open(P.RQF))
    FU, SU = u_rows(rq)
    files = sorted((f for f in os.listdir(IN) if f.startswith('piece_') and f.endswith('.json.gz')))
    mine = [f for i, f in enumerate(files) if i % NPARTS == PART]
    fi = open(os.path.join(OUT, 'uinf_%d.tsv' % PART), 'a')
    for fn in mine:
        outp = os.path.join(OUT, fn)
        if os.path.exists(outp):
            continue
        t0 = time.time()
        with gzip.open(os.path.join(IN, fn), 'rt') as fo:
            r = json.load(fo)
        bid = r['box']
        U = r.get('udat')
        ratio, cdist, cin_after = (0.0, 0.0, 0)
        if U is None:
            status, ok2 = ('no_udat', False)
            r['u_pdl'] = None
        elif bid not in rects:
            status, ok2 = ('no_rect', bool(r.get('u_ok')))
            r['u_pdl'] = None
        else:
            stem, rr = rects[bid]
            e_old = [list(U['rR']), list(U['rI'])]
            need = [[0, 0], [0, 0]]
            cd = []
            for j in (0, 1):
                lo_re, hi_re, lo_im, hi_im = rr[j]
                assert lo_re <= hi_re and lo_im <= hi_im, 'bad rect %s %d' % (bid, j)
                need[0][j] = need_rect(U, j, False, lo_re, hi_re)
                need[1][j] = need_rect(U, j, True, lo_im, hi_im)
                cd.append(abs(complex(U['cR'][j] - (lo_re + hi_re) / 2, U['cI'][j] - (lo_im + hi_im) / 2)) / SC)
                U['rR'][j] = max(U['rR'][j], need[0][j])
                U['rI'][j] = max(U['rI'][j], need[1][j])
            assert all((rect_in(U, j, im, rr[j][2 * im], rr[j][2 * im + 1]) for j in (0, 1) for im in (0, 1))), 'rect not inside %s' % bid
            U['F'] = FU
            ok2, worst2 = P.TM.kcheck(U, SU)
            del U['F']
            cin_after = sum((1 for q in r['records'] if not (NP.boxInR(q['D'], U, 0) and NP.boxInR(q['D'], U, 1))))
            ratio = max((max(U['rR'][j] / max(1, e_old[0][j]), U['rI'][j] / max(1, e_old[1][j])) for j in (0, 1)))
            cdist = max(cd)
            grew = any((U['rR'][j] > e_old[0][j] or U['rI'][j] > e_old[1][j] for j in (0, 1)))
            status = 'inflated' if grew else 'already_in'
            r.update(u_ok=bool(ok2), u_worst=worst2, udat=U, u_inflate_ver='n1uinf_v1', u_pdl=dict(module=stem, rU80=rr, e_old=e_old, need=need, e_new=[list(U['rR']), list(U['rI'])], margin=MARGIN, cdist=cd, cin_fail_after=cin_after))
        P.dump_atomic(r, outp)
        fi.write('%s\t%s\t%s\t%.4g\t%.3g\t%d\t%.1f\n' % (bid, status, bool(ok2), ratio, cdist, cin_after, time.time() - t0))
        fi.flush()
    fi.close()
if __name__ == '__main__':
    main()
