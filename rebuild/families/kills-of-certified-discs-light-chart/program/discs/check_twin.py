"""How the check takes the centre and the inverse to its own degree."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import packed_poly as T
import newton_twin as C


def xR(KR, KC, X):
    return [T.csan(KR, T.ccast(KC, KR, x)) for x in X]


def yR(KR, KY, Y):
    return [[T.csan(KR, T.ccast(KY, KR, y)) for y in row] for row in Y]


# ---- kill ops (MixTMKillOpsV1) ----
