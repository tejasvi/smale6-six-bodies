"""ring_search.py K J OUT DEPTH LEAVES EXACT: searches the halving tree of one cell of the middle ring. The search itself is e4prod_v9.py;
this file gives it the box (x2 in [K/2, (K+1)/2], x3 in [J/2, (J+1)/2], W2 in [-64, 64] x [0, 64], W3 in [-64, 64]^2) and one test more, code 15:
a small box is closed when it lies outside the ring or inside the tube. With TA = max(RA, 4 x2), TB = max(30, 4 x2) at the upper end of x2:
  O1  |W2| < 16 and |W3| < 16;   O2  |W2| >= TA and |W3| >= TB;   O3  |W2| >= TA and |W3| < |W2|;   O4  |W3| >= TB and |W2| < |W3|;
  OT  BK (|Re W2 - x2| + |Im W2| + |Re W3 - x3| + |Im W3|) <= x3 - x2, for all points of the box.
The test is made in floating point for the choice and once more in integers at scale 2^32. RA and BK come from the environment (RING_RA, RING_BK)."""
import os, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
R = 64.0; BK = int(os.environ['RING_BK']); RA = int(os.environ['RING_RA'])
k, j = int(sys.argv[1]), int(sys.argv[2])
os.environ['ROOTBOX'] = ','.join(str(v) for v in (k / 2, (k + 1) / 2, j / 2, (j + 1) / 2, -R, R, 0.0, R, -R, R, -R, R))
if k >= 18 and j <= k + 3:
    os.environ['FORCEDIAG'] = '1'
import e4prod_v9 as EP

U = 1 << 32
_codes, _check, _check_t6 = EP.out_codes, EP.out_check, EP.T6.out_check


def ring_float(C, tc):
    x2lo, x2hi = C[:, 0], C[:, 1]
    x3lo, x3hi = (x2lo + C[:, 2], x2hi + C[:, 3]) if tc else (C[:, 2], C[:, 3])
    tlo = x3lo - x2hi
    mx = lambda lo, hi: np.maximum(np.abs(lo), np.abs(hi))
    mn = lambda lo, hi: np.where((lo <= 0) & (hi >= 0), 0.0, np.minimum(np.abs(lo), np.abs(hi)))
    M2 = mx(C[:, 4], C[:, 5]) ** 2 + mx(C[:, 6], C[:, 7]) ** 2; m2 = mn(C[:, 4], C[:, 5]) ** 2 + mn(C[:, 6], C[:, 7]) ** 2
    M3 = mx(C[:, 8], C[:, 9]) ** 2 + mx(C[:, 10], C[:, 11]) ** 2; m3 = mn(C[:, 8], C[:, 9]) ** 2 + mn(C[:, 10], C[:, 11]) ** 2
    TA = np.maximum(float(RA), 4 * x2hi) ** 2; TB = np.maximum(30.0, 4 * x2hi) ** 2
    o1 = (M2 < 256) & (M3 < 256); o2 = (m2 >= TA) & (m3 >= TB); o3 = (m2 >= TA) & (M3 < m2); o4 = (m3 >= TB) & (M2 < m3)
    d2 = np.maximum(np.abs(C[:, 4] - x2hi), np.abs(C[:, 5] - x2lo)) + mx(C[:, 6], C[:, 7])
    d3 = np.maximum(np.abs(C[:, 8] - x3hi), np.abs(C[:, 9] - x3lo)) + mx(C[:, 10], C[:, 11])
    return o1 | o2 | o3 | o4 | (BK * (d2 + d3) <= tlo)


def ring_int(box, tc):
    (C0, H0), (C1, H1) = box[0], box[1]
    x2lo = C0 - H0; x2hi = C0 + H0
    if tc:
        C1, H1 = C0 + C1, H0 + H1
    x3lo = C1 - H1; x3hi = C1 + H1; tlo = x3lo - x2hi
    mx = lambda c, h: abs(c) + h
    mn = lambda c, h: max(0, abs(c) - h)
    (a, ha), (b, hb), (c, hc), (d, hd) = box[2], box[3], box[4], box[5]
    M2 = mx(a, ha) ** 2 + mx(b, hb) ** 2; m2 = mn(a, ha) ** 2 + mn(b, hb) ** 2
    M3 = mx(c, hc) ** 2 + mx(d, hd) ** 2; m3 = mn(c, hc) ** 2 + mn(d, hd) ** 2
    TA = max(RA * U, 4 * x2hi) ** 2; TB = max(30 * U, 4 * x2hi) ** 2
    if (M2 < (16 * U) ** 2 and M3 < (16 * U) ** 2) or (m2 >= TA and m3 >= TB) or (m2 >= TA and M3 < m2) or (m3 >= TB and M2 < m3):
        return True
    d2 = max(abs(a - ha - x2hi), abs(a + ha - x2lo)) + mx(b, hb)
    d3 = max(abs(c - hc - x3hi), abs(c + hc - x3lo)) + mx(d, hd)
    return BK * (d2 + d3) <= tlo


def codes(C, tc):
    oc = _codes(C, tc)
    return np.where((oc < 0) & ring_float(C, tc), 15, oc).astype(np.int8)


EP.out_codes = codes
EP.out_check = lambda box, tc, code: ring_int(box, tc) if code == 15 else _check(box, tc, code)
EP.T6.out_check = lambda box, tc, code: ring_int(box, tc) if code == 15 else _check_t6(box, tc, code)
if __name__ == '__main__':
    EP.main()
