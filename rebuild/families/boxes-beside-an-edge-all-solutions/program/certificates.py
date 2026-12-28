"""certificates.py: a tube for each of the 120 solutions over a box |tau - tauc| <= h, |t - tc| <= ht."""
import corner_kit as DK
import edge_kit as CK
import end_kit as EK
mp = EK.mp; RADII = [EK.fx(mp.mpf(10) ** -e) for e in (12, 9, 7, 6, 5, 4, 3, 2)]


def one(pr, kind, zs, BT, box, z, refs):
    C = BT['C']; zf, xf, rf = CK.track(pr, *box, z, refs, CK.rot_refs(pr, BT['b0'], z, refs)); kc, why = EK.krawczyk(pr, BT, zf, xf, RADII); assert kc is not None, why
    envD = EK.cert_steps(C, pr['rot'], kc['envB'], rf); assert envD is not None; fs, kills, certs = CK.class_data(pr, BT, envD)
    return dict(kind=kind, rad=kc['rad'], A=kc['A'], zf=zf, xf=xf, rf=rf, fs=fs, kills=kills, certs=certs, zsT=EK.ev_tk(zs.t, envD, C), comps=[EK.ev_tk(e.t, envD, C) for e in pr['comps'].values()])


def branch(pr, b, z, word):
    """values of the steps at a rough solution; word: for a cube root 0, 1, 2 = which of the three, for a square root 0 or 1 = its sign"""
    env = [z] + CK.base_env_pt(b); out = []; word = iter(word)
    for kind, R in pr['steps']:
        v = EK.ev_c(R.t, env); x = 1 / v if kind == 'inv' else mp.cbrt(v) * CK.W3 ** int(next(word)) if kind == 'cbrt' else (-1) ** int(next(word)) / mp.sqrt(v); env.append(x); out.append(x)
    return out


def base(box): mp.mp.dps = 60; BT, why = CK.base_tk(*box); assert BT is not None, why; return BT


def edge(box, starts):
    """starts: (family, branches, rough z) for each solution, in the order of the files"""
    BT = base(box); b0 = BT['b0']; recs = []
    for kind, word, z in starts:
        pr = CK.PROGS[kind]; z1, refs = CK.newton(pr, b0, z, branch(pr, b0, z, word)); assert abs(z1 - z) < mp.mpf('1e-3') * max(1, abs(z)), 'another solution'
        recs.append(one(pr, kind, CK.ZS[kind], BT, box, z1, refs))
    return dict(box=box, recs=recs, basecands=BT['cands'])


def corner(box):
    """solutions from formulas of leading order; FT and FU give each solution twice, with the other sign of all u's: the first one counts"""
    BT = base(box); b0 = BT['b0']; recs = []; keys = []; close = lambda x, y: abs(x - y) < mp.mpf(10) ** -30 * (1 + abs(y)); found = []
    for fam, cons, lab, z0, r0 in DK.seeds(b0):
        pr = DK.PROGS[(fam, cons)]; z, _ = CK.newton(pr, b0, z0, list(r0)); env = [z] + CK.base_env_pt(b0); refs = EK.run_steps_pt(pr['steps'], list(env), _); env += refs
        q = pr['sv'](0); s, v = (EK.ev_c(q[n][0].t, env) * b0['tau'] ** q[n][1] for n in ('s', 'v'))
        if fam in ('FT', 'FU') and any(close(s, a) and close(v, c) for a, c in keys): continue
        keys.append((s, v)); found.append((pr, fam + {(1,): 'p', (-1,): 'm', (): ''}[tuple(cons)], z, refs))
    for pr, kind, z, refs in found: recs.append(one(pr, kind, pr['zs'], BT, box, z, refs))
    return dict(box=box, recs=recs, basecands=BT['cands'])
