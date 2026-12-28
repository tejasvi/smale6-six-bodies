"""r5c0_hull_twin_v3.py:
the twin of the kernel check r5HullB (mixk/sem/MixTMR5HullV1.lean):
  stage 1: my front end r5frontV2_<cls>_<lift> (MixTMR5FrontV2) on the record env (MixTMRecGlueV1: plin80 params,
           encP(P_j) + ceil(rad_j / 2^16), ks / 2^80 at 9..11) -> 24 valBL input-slot TMs (+ sgA register);
r5c0_hull_v2(rec, g=8, W=160) -> dict(ok, flag1, flag2, hulls, hs1, hs2): hulls [(slot, (re_c, re_r), (im_c, im_r))] at 2^80;
hs1 = [(reg, cr, ci, e, rr, ri)] for stage 1 (the sgA hull), hs2 for stage 2 (lay5 registers), at the kit scale (HullD).
"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mixtm4_twin_v1 as T
import mixfact_twin_v1 as F
import r5c0_kins_v2 as R5
import r5c0_hull_twin_v1 as H1

KC_JSON = (__import__('os').path.dirname(__import__('os').path.abspath(__file__)) + '/r5c0_kins_v1.json')
_KC = None


def kc_prog():
    global _KC
    if _KC is None:
        d = json.load(open(KC_JSON))
        _KC = ([tuple(x) for x in d['prog']], {int(k): v for k, v in d['lay5_regs'].items()})
    return _KC


CLS = {0: 'mix1', 1: 'mix1', 2: 'mix2', 3: 'mix3', 'mix1': 'mix1', 'mix2': 'mix2', 'mix3': 'mix3'}


def load_mrec(path, cls_map=None):
    d = json.load(open(path))
    deg = 0
    P = []
    for mons in d['P']:
        D = max(int(m[0]) + int(m[1]) + int(m[2]) for m in mons)
        deg = max(deg, D)
        # triangular nesting: T3[i][j][l] for i + j + l <= D (the kernel's encPart walks the actual list lengths)
        T3 = [[[(0, 0)] * (D + 1 - i - j) for j in range(D + 1 - i)] for i in range(D + 1)]
        for m in mons:
            T3[int(m[0])][int(m[1])][int(m[2])] = (int(m[3]), int(m[4]))
        P.append(T3)
    cls = d['cls'] if isinstance(d['cls'], str) else (cls_map or {1: 'mix1', 2: 'mix2', 3: 'mix3'})[int(d['cls'])]
    return dict(cls=cls, pc=[int(x) for x in d['pc']], h=[int(x) for x in d['h']], P=P, rad=[int(x) for x in d['rad']],
                ks=[int(x) for x in d['ks']], sg=bool(d['sg']), deg=deg, src=d.get('src'))


def r5c0_hull_v2(rec, g=8, W=160):
    K = T.mk_kit(g, 64, W)
    env = H1.env_rec(K, rec)
    front, outs = R5.build_front(rec['cls'], -1 if rec['sg'] else 1)
    regs1, flag1 = R5.kvalues(K, env, front)
    env2 = [regs1[r] for r in outs[:24]]
    prog2, lay5 = kc_prog()
    regs2, flag2 = R5.kvalues(K, env2, prog2)
    sh = 80 - K.S
    hs1, hs2, hulls = [], [], []
    d = F.hull_data(K, regs1[outs[24]])
    hs1.append((outs[24],) + d)
    hulls.append((2, (d[0] * 2 ** (80 - d[2]), d[3] * 2 ** sh), (d[1] * 2 ** (80 - d[2]), d[4] * 2 ** sh)))
    for s in R5.OUT_SLOTS:
        r = lay5[s]
        d = F.hull_data(K, regs2[r])
        hs2.append((r,) + d)
        hulls.append((s, (d[0] * 2 ** (80 - d[2]), d[3] * 2 ** sh), (d[1] * 2 ** (80 - d[2]), d[4] * 2 ** sh)))
    return dict(ok=bool(flag1 and flag2), flag1=bool(flag1), flag2=bool(flag2), hulls=hulls, hs1=hs1, hs2=hs2,
                kit=dict(g=g, W=W, S=64))


def rel_widths(hulls):
    out = {}
    for s, (rc, rr), (ic, ir) in hulls:
        c = abs(complex(rc, ic))
        out[s] = round(max(rr, ir) / c, 4) if c > 0 else float('inf')
    return out
