#!/usr/bin/env python3
"""run_tubes.py ARGUMENTS OF tubes.py: starts tubes.py with the exact tests in C (ptmc1_cfast_v2.c). TRACK=C: the continuation runs in C too (npg_ngfast_v1.c);
TRACK=numpy: in numpy. The two give other last digits, so every record names the one it was made with. All tests are exact in both."""
import os, runpy, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.set_int_max_str_digits(0)
import ptm_gen_mm_v2 as G  # noqa: E402
import ptmc1_rb_v2 as RB2  # noqa: E402
import ptmc1_fast_v1 as FAST  # noqa: E402
FAST.install(G.B, G.RB)
import ptmc1_cfast_v3 as CF  # noqa: E402
CF.install(G.B, G.RB, RB2)
if os.environ.get('TRACK') == 'C':
    import numpy as np  # noqa: E402
    import npg_ngfast_v1 as NG  # noqa: E402
    NG.G = G
    _track_old = G.track

    def _track_c(fs, seed, c, h, Z, nsteps=40):
        K = fs.K; m = K['m']; N_ = len(Z[0])
        ps_ = [list(G.base_arrays(c, h, Z, sig)) for sig in np.linspace(0.0, 1.0, nsteps + 1)[1:]]; np_ = len(ps_[0])
        A = np.empty((nsteps, np_, N_), dtype=complex)
        for t_, q_ in enumerate(ps_):
            for j_, a_ in enumerate(q_):
                A[t_, j_] = a_
        pr = NG.kind_prog(K, fs.SC, np_); z = np.empty((m, N_), dtype=complex); e = np.empty(nsteps + 1); sd = np.array([complex(v) for v in seed], dtype=complex)
        if len(sd) != m or NG._L.ng_track(pr.p, N_, sd.ctypes.data, nsteps, A.ctypes.data, 4, 3, z.ctypes.data, e.ctypes.data):
            return _track_old(fs, seed, c, h, Z, nsteps)
        ok = bool(np.isfinite(e[:-1]).all() and (e[:-1] <= 1e-3).all())
        return [z[k].copy() for k in range(m)], bool(ok and np.isfinite(e[-1]) and e[-1] < 1e-9), float(e[-1])
    G.track = _track_c
os.environ['FASTMIRROR'] = '0'
sys.argv = [os.path.join(HERE, 'tubes.py')] + sys.argv[1:]
runpy.run_path(sys.argv[0], run_name='__main__')
