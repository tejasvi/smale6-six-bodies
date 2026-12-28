"""The numbers of the second form for one ball and one angle, by the same steps and with the same roundings as gen_qbq_chq_v1 writes them in Lean.
With Y = P/Q: |Y - Pc| <= RY; G = 1 + mu2 u Y^3 + mu3 v and (Q^3 - 1)(1 - G) = G, so |Q^3 - 1| <= g / (1 - g); near Q = 1 the thin bound pins Q to v;
near the other two roots |P| = |Y| |Q| and the thin bound is violated."""
from fractions import Fraction as Fr


def thinK(S3HI, AMIN, mu2hi, mu3lo, mu3hi, ulo, uhi, vhi, Plo, Phi, Qhi, R12, up):
    BH = 1 + mu2hi * uhi ** 3 * Phi + mu3hi * vhi ** 3 * Qhi
    return up((3 * S3HI * (uhi * vhi * Phi * Qhi) ** 2 * BH / AMIN + mu2hi * (vhi * Qhi) ** 2 * (uhi ** 2 + Phi ** 2) * R12 ** 3)
              / (mu3lo * (ulo * Plo) ** 2))


def qnum(T0, RY, g, RS, RMv, AMIN, S3LO, S3HI, vlo, vhi, ulo, uhi, mu2hi, mu3lo, mu3hi, u2m1, P2m1c, up, dn, sqrt_up, sqrt_dn):
    assert 0 < g < 1, g
    iT = 1 / T0
    EQ3q = up(g / (1 - g))
    R1Qq = up(4 * EQ3q / 3)
    assert R1Qq < S3LO
    # Q ~ 1: coarse
    RPc = up(RY * (1 + R1Qq) + iT * R1Qq)
    Plo_c, Phi_c = iT - RPc, iT + RPc
    Qlo_c, Qhi_c = 1 - R1Qq, 1 + R1Qq
    P2m1_c = P2m1c - RPc * (2 * iT + RPc)
    assert P2m1_c > 0
    R12_c = sqrt_up(up(3 * uhi ** 2 * Phi_c ** 2 / (u2m1 * P2m1_c)))
    K_c = thinK(S3HI, AMIN, mu2hi, mu3lo, mu3hi, ulo, uhi, vhi, Plo_c, Phi_c, Qhi_c, R12_c, up)
    Mq_c = up(R1Qq * (2 + R1Qq))
    B2_c = dn(3 * (vlo * Qlo_c) ** 2 / (RS * Mq_c))
    s2_c = sqrt_dn(B2_c)
    B3_c = B2_c * s2_c
    VQ_c = up(K_c / B3_c)
    SUMlo = 2 - RMv - R1Qq
    assert SUMlo > 0
    tinyQ = up(VQ_c / SUMlo)
    RQv = up(tinyQ + RMv)
    RPv = up(RY * (1 + RQv) + iT * RQv)
    EQ3v = up(RQv * (3 + 3 * RQv + RQv ** 2))
    # Q ~ w, w^2
    Plo_w = dn((iT - RY) * (1 - R1Qq)); Phi_w = up((iT + RY) * (1 + R1Qq))
    assert Plo_w > 1
    P2m1_w = dn(Plo_w ** 2 - 1)
    R12_w = sqrt_up(up(3 * uhi ** 2 * Phi_w ** 2 / (u2m1 * P2m1_w)))
    Qhi_w = 1 + R1Qq
    K_w = thinK(S3HI, AMIN, mu2hi, mu3lo, mu3hi, ulo, uhi, vhi, Plo_w, Phi_w, Qhi_w, R12_w, up)
    L0w = S3LO - RS - R1Qq * (2 + R1Qq)
    Mqw = S3HI + R1Qq * (2 + R1Qq)
    B2w = dn(3 * (vlo * (1 - R1Qq)) ** 2 / (RS * Mqw))
    s2w = sqrt_dn(B2w)
    B3w = B2w * s2w
    assert L0w * B3w > K_w, (L0w * B3w, K_w)
    return dict(g=g, EQ3q=EQ3q, R1Qq=R1Qq, RPc=RPc, Plo_c=Plo_c, Phi_c=Phi_c, Qlo_c=Qlo_c, Qhi_c=Qhi_c, P2m1_c=P2m1_c, R12_c=R12_c,
                K_c=K_c, Mq_c=Mq_c, B2_c=B2_c, s2_c=s2_c, B3_c=B3_c, VQ_c=VQ_c, SUMlo=SUMlo, tinyQ=tinyQ, RQv=RQv, RPv=RPv, EQ3v=EQ3v,
                Plo_w=Plo_w, Phi_w=Phi_w, P2m1_w=P2m1_w, R12_w=R12_w, Qhi_w=Qhi_w, K_w=K_w, L0w=L0w, Mqw=Mqw, B2w=B2w, s2w=s2w, B3w=B3w)
