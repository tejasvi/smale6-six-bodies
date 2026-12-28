#!/usr/bin/env python3
"""program text"""
import hashlib, importlib.util, os, sys
_d = os.path.dirname(os.path.abspath(__file__))
def _load(fn, sha, name):
    p = os.path.join(_d, fn)
    with open(p, "rb") as fh: h = hashlib.sha256(fh.read()).hexdigest()[:16]
    if h != sha: sys.exit("REFUSED: %s sha256 prefix %s, expected %s" % (p, h, sha))
    s = importlib.util.spec_from_file_location(name, p); m = importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
if os.environ.get("C41_C2_FOLLOW") == "1": sys.exit("REFUSED: C41_C2_FOLLOW=1 would install a second follower")
_F = _load("c41_follower_v4.py", "b2868b4af5a9856a", "c41_follower_v4")
_C = _load("c41_cl2_gen_a_v1.py", "b837717285dbb64d", "c41_cl2_gen_row5a")
SEP = float(os.environ.get("C41_PAIR_SEP", "0.02")); N = dict(asked=0, not_pairs=0, tried=0, made=0)
def sign_pair(a, b, sep=SEP):
    """same s and v (relative distance < sep) and at least one of u12, u13, u23 with the opposite sign"""
    if abs(a[0] - b[0]) > sep * abs(b[0]) or abs(a[1] - b[1]) > sep * abs(b[1]): return False
    return any(abs(a[m] + b[m]) < 0.3 * abs(b[m]) for m in (2, 3, 4))
def make_cl2(node):
    N["asked"] += 1; r = list(node["deferred"]); left = list(range(len(r)))
    while left:
        i = left.pop(0); j = next((k for k in sorted(left, key=lambda k: abs(r[k][0] - r[i][0])) if sign_pair(r[i], r[k])), None)
        if j is None: N["not_pairs"] += 1; return None
        left.remove(j)
    N["tried"] += 1; c = _C.make_cl2(node)
    if c is not None: N["made"] += 1
    return c
import atexit; atexit.register(lambda: print("[PAIR] cluster leaf calls: %s" % N, flush=True))
