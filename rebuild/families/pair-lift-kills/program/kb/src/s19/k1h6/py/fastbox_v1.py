""
import collections, os
ST = dict(env=0, env_new=0, oldrun=0, oldok=0, oldskip=0)
def install(D, E, PO):
    G = D.G
    if getattr(G, '_env_kept', False): return
    r0, keep = G.root_env, collections.OrderedDict()
    def root_env(c, KS):
        k = (id(KS), repr((c['pc'], c['h'], c['x0'], c['rR'], c['rI']))) if isinstance(c, dict) and 'x0' in c else None; ST['env'] += 1
        if k is None: return r0(c, KS)
        if k in keep: keep.move_to_end(k); a, b, env = keep[k]; return a, b, list(env)
        ST['env_new'] += 1; v = r0(c, KS); keep[k] = (v[0], v[1], list(v[2]))
        while len(keep) > 6: keep.popitem(last=False)
        return v
    G.root_env = root_env; G._env_kept = True
def base(E, b):
    """EBox on the registers of the box b (b.e14 is there, no mass sign)"""
    D = E.D; f = E.EBox.__new__(E.EBox); f.__dict__.update({k: b.__dict__[k] for k in ('path', 'sgn', 'up', 'rel', 'e9', 'rec', 'e14', 'rtx', 'bx') if k in b.__dict__}); f.__dict__.update(lim=getattr(b, 'lim', 0), md=(1, 1), kind=None, why='', sc=0., share=None, ax=None); f.core(D.JS, False)
    def again(md): f.kind = None; f.why = ''; f.sc = 0.; [f.__dict__.pop(q, None) for q in ('fs', 'l1', 'tl', 'wd')]; f.core(D.JS, True)
    f.more(again); return f
def old_wanted():
    if ST['oldrun'] < 10 or ST['oldok'] * 12 >= ST['oldrun']: return True
    ST['oldskip'] += 1; return ST['oldskip'] % 12 == 0
