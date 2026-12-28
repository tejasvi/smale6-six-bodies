static N s_adf(const N &l, const N &H) { return (nsub(l, H) + nsub(H, l)); }
static int s_ge1(const N &Q, const N &za, const N &zb, const N &o) { return (((Q + o) * (Q + o)) < ((s_adf(za, ((N)549755813888ull)) * s_adf(za, ((N)549755813888ull))) + (s_adf(zb, ((N)549755813888ull)) * s_adf(zb, ((N)549755813888ull))))); }
static int s_reh(const N &Hk, const N &K1, const N &K2, const N &dk, const N &za, const N &zb, const N &o) { return (((((K1 * za) + (Hk * zb)) + (K2 * ((N)549755813888ull))) + ((((s_adf(K1, Hk) + s_adf(K2, Hk)) * o) + (dk * ((s_adf(za, ((N)549755813888ull)) + s_adf(zb, ((N)549755813888ull))) + o))) + ((N)549755813888ull))) < (((K1 * ((N)549755813888ull)) + (Hk * za)) + (K2 * zb))); }
static N s_s3r(const N &H3, const N &X, const N &X2, const N &Y2) { return (((X * nsub((X2 + ((N)K_n0)), (((N)3ull) * Y2))) + H3) & ((N)18446744073709551615ull)); }
static N s_ylm2(const N &a, const N &b, const N &n, const N &h) { return ((ndiv((((a << (int)((N)28ull)) + h) & ((N)K_n1)), n) & ((N)4095ull)) + ((ndiv((nsub(((((N)1ull) << (int)((N)400ull)) + h), (b << (int)((N)28ull))) & ((N)K_n1)), n) & ((N)4095ull)) << (int)((N)12ull))); }
static N s_ylm1(const N &a, const N &b, const N &n) { return s_ylm2(a, b, n, ((n << (int)((N)11ull)) + (n >> (int)((N)1ull)))); }
static N s_ylm0(const N &a, const N &b) { return s_ylm1(a, b, (((a * a) + (b * b)) & ((N)K_n1))); }
static N s_ylm(const N &Y) { return s_ylm0(((Y & ((N)67108863ull)) + ((N)K_n2)), ((Y >> (int)((N)26ull)) + ((N)K_n2))); }
static N s_yst4(const N &Y1, const N &Y2, const N &X1, const N &X2, const N &D, const N &KD) { return ((ndiv(((Y1 + Y1) + ndiv((((X1 << (int)((N)30ull)) + KD) & ((N)K_n1)), D)), ((N)3ull)) & ((N)67108863ull)) + ((ndiv(((Y2 + Y2) + ndiv((((X2 << (int)((N)30ull)) + KD) & ((N)K_n1)), D)), ((N)3ull)) & ((N)67108863ull)) << (int)((N)26ull))); }
static N s_yst3(const N &g1, const N &g2, const N &Y1, const N &Y2, const N &s1, const N &s2, const N &D) { return s_yst4(Y1, Y2, ((g1 * s1) + (g2 * s2)), nsub(((g2 * s1) + (((N)1ull) << (int)((N)640ull))), (g1 * s2)), D, (D << (int)((N)24ull))); }
static N s_yst2(const N &g1, const N &g2, const N &Y1, const N &Y2, const N &a, const N &b, const N &aa, const N &bb) { return s_yst3(g1, g2, Y1, Y2, nsub((aa + (((N)1ull) << (int)((N)420ull))), bb), ((a + a) * b), (((aa + bb) & ((N)K_n1)) * ((aa + bb) & ((N)K_n1)))); }
static N s_yst1(const N &g1, const N &g2, const N &Y1, const N &Y2, const N &a, const N &b) { return s_yst2(g1, g2, Y1, Y2, a, b, (a * a), (b * b)); }
static N s_yst(const N &g1, const N &g2, const N &Y) { return s_yst1(g1, g2, (Y & ((N)67108863ull)), (Y >> (int)((N)26ull)), ((Y & ((N)67108863ull)) + ((N)K_n2)), ((Y >> (int)((N)26ull)) + ((N)K_n2))); }
static N s_ystn(const N &g1, const N &g2, const N &n, const N &Y0) { N Y = Y0; for (int i = 0; i < (int)n; i++) Y = s_yst(g1, g2, Y); return Y; }
static N s_rs39(const N &z) { return (z + ((N)K_n3)); }
static N s_yst0(const N &e, const N &m) { return (nsub(((((e & ((N)67108863ull)) * m) + (nsub(((N)4096ull), m) << (int)((N)24ull))) >> (int)((N)10ull)), ((N)50331648ull)) + (nsub(((((e >> (int)((N)26ull)) * m) + (nsub(((N)4096ull), m) << (int)((N)24ull))) >> (int)((N)10ull)), ((N)50331648ull)) << (int)((N)26ull))); }
static N s_cr3(const N &n) { return ((n <= ((N)4503599627370496ull)) ? ((n <= ((N)17592186044416ull)) ? ((n <= ((N)1099511627776ull)) ? ((n <= ((N)274877906944ull)) ? ((N)72ull) : ((N)91ull)) : ((n <= ((N)4398046511104ull)) ? ((N)114ull) : ((N)144ull))) : ((n <= ((N)281474976710656ull)) ? ((n <= ((N)70368744177664ull)) ? ((N)181ull) : ((N)228ull)) : ((n <= ((N)1125899906842624ull)) ? ((N)287ull) : ((N)362ull)))) : ((n <= ((N)1152921504606846976ull)) ? ((n <= ((N)72057594037927936ull)) ? ((n <= ((N)18014398509481984ull)) ? ((N)456ull) : ((N)575ull)) : ((n <= ((N)288230376151711744ull)) ? ((N)724ull) : ((N)912ull))) : ((n <= ((N)K_n4)) ? ((n <= ((N)4611686018427387904ull)) ? ((N)1149ull) : ((N)1448ull)) : ((n <= ((N)K_n5)) ? ((N)1825ull) : ((N)2299ull))))); }
static N s_off(const N &z) { return (nsub(z, ((N)549755813888ull)) + nsub(((N)549755813888ull), z)); }
static N s_mky(const N &za, const N &zb, const N &old, const N &e) { return ((old == ((N)0ull)) ? s_ystn(s_rs39(za), s_rs39(zb), ((N)4ull), s_yst0(e, s_cr3(((s_off(za) * s_off(za)) + (s_off(zb) * s_off(zb)))))) : s_yst(s_rs39(za), s_rs39(zb), old)); }
static N s_s3i(const N &H3, const N &Y, const N &X2, const N &Y2) { return (((Y * nsub(((((N)3ull) * X2) + ((N)K_n0)), Y2)) + H3) & ((N)18446744073709551615ull)); }
static N s_mdl(const N &u, const N &v) { return (((((((N)16ull) * v) + (((N)7ull) * u)) + (((N)9ull) * nsub(u, v))) >> (int)((N)4ull)) + 1); }
static N s_sqr1(const N &q, const N &x) { return (((x * x) >> (int)q) + ((N)1ull)); }
static N s_tv(const N &E) { return (ndiv((s_sqr1(((N)26ull), s_sqr1(((N)26ull), E)) * ((N)671088640ull)), (((N)3ull) * nsub(((N)67108864ull), E))) + ((N)513ull)); }
static int s_brc2(const N &A1, const N &A2, const N &B1, const N &B2) { return (((((N)25ull) * (s_adf(B1, B2) * s_adf(B1, B2))) + 1) <= (((N)39ull) * (nsub(A1, A2) * nsub(A1, A2)))); }
static int s_brc(const N &l1, const N &l2, const N &c1, const N &c2) { return s_brc2((((l1 * c1) + (((N)8192ull) * l2)) + (((N)2048ull) * c2)), (((l2 * c2) + (((N)8192ull) * l1)) + (((N)2048ull) * c1)), (((l1 * c2) + (l2 * c1)) + ((N)33554432ull)), ((((N)8192ull) * (l1 + l2)) + (((N)2048ull) * (c1 + c2)))); }
static N s_s2r(const N &cA, const N &X, const N &Y) { return (nsub(((X * X) + cA), (Y * Y)) & ((N)18446744073709551615ull)); }
static N s_pck(const N &a, const N &b) { return ((a & ((N)16383ull)) + ((b & ((N)16383ull)) << (int)((N)14ull))); }
static N s_mks7(const N &o1, const N &o2, const N &l1, const N &l2) { return (((((l1 + l2) + (o1 + o2)) << (int)((N)13ull)) <= (((l1 * o1) + (l2 * o2)) + ((N)134217728ull))) ? s_pck(l1, l2) : s_pck(nsub(((N)16384ull), l1), nsub(((N)16384ull), l2))); }
static N s_mks6(const N &old, const N &l1, const N &l2) { return ((old == ((N)0ull)) ? s_pck(l1, l2) : s_mks7((old & ((N)16383ull)), (old >> (int)((N)14ull)), l1, l2)); }
static N s_mks5(const N &zb, const N &old, const N &A, const N &B) { return s_mks6(old, (((N)8192ull) + A), ((((N)549755813888ull) <= zb) ? nsub(((N)8192ull), B) : (((N)8192ull) + B))); }
static N s_mks4(const N &za, const N &zb, const N &old, const N &c1, const N &c2) { return s_mks5(zb, old, ((((N)549755813888ull) <= za) ? c1 : c2), ((((N)549755813888ull) <= za) ? c2 : c1)); }
static N s_rdv(const N &x, const N &m) { return ndiv(((x << (int)((N)8ull)) + (m >> (int)((N)1ull))), m); }
static N s_mks3(const N &za, const N &zb, const N &old, const N &nb, const N &m, const N &r) { return s_mks4(za, zb, old, s_rdv(r, m), s_rdv(ndiv((nb << (int)((N)29ull)), r), m)); }
static N s_nwt(const N &s, const N &m) { return ((m + ndiv(s, m)) >> (int)((N)1ull)); }
static N s_nwt2(const N &s, const N &m) { return s_nwt(s, s_nwt(s, m)); }
static N s_pw2(const N &t) { return ((t <= ((N)1125899906842624ull)) ? ((t <= ((N)4398046511104ull)) ? ((t <= ((N)274877906944ull)) ? ((t <= ((N)68719476736ull)) ? ((N)262144ull) : ((N)524288ull)) : ((t <= ((N)1099511627776ull)) ? ((N)1048576ull) : ((N)2097152ull))) : ((t <= ((N)70368744177664ull)) ? ((t <= ((N)17592186044416ull)) ? ((N)4194304ull) : ((N)8388608ull)) : ((t <= ((N)281474976710656ull)) ? ((N)16777216ull) : ((N)33554432ull)))) : ((t <= ((N)288230376151711744ull)) ? ((t <= ((N)18014398509481984ull)) ? ((t <= ((N)4503599627370496ull)) ? ((N)67108864ull) : ((N)134217728ull)) : ((t <= ((N)72057594037927936ull)) ? ((N)268435456ull) : ((N)536870912ull))) : ((t <= ((N)4611686018427387904ull)) ? ((t <= ((N)1152921504606846976ull)) ? ((N)1073741824ull) : ((N)2147483648ull)) : ((t <= ((N)K_n4)) ? ((N)4294967296ull) : ((N)8589934592ull))))); }
static N s_rt3(const N &t) { return s_nwt(t, s_nwt2(t, s_pw2(t))); }
static N s_mks2(const N &za, const N &zb, const N &old, const N &na, const N &nb, const N &m) { return s_mks3(za, zb, old, nb, m, s_rt3(((m + na) << (int)((N)29ull)))); }
static N s_mks1(const N &za, const N &zb, const N &old, const N &na, const N &nb) { return s_mks2(za, zb, old, na, nb, s_nwt2(((na * na) + (nb * nb)), (na + nb))); }
static N s_mh4(const N &L1, const N &L2) { return s_pck((((L1 + ((N)K_n7)) & ((N)K_n1)) >> (int)((N)95ull)), (((L2 + ((N)K_n7)) & ((N)K_n1)) >> (int)((N)95ull))); }
static N s_mh3(const N &a, const N &b, const N &w1, const N &w2) { return s_mh4(nsub(((a * w1) + ((N)K_n8)), (b * w2)), ((a * w2) + (b * w1))); }
static N s_mh2(const N &a, const N &b, const N &h1, const N &h2, const N &t1, const N &t2) { return s_mh3(a, b, nsub(((N)K_n9), nsub(((h1 * t1) + ((N)K_n10)), (h2 * t2))), nsub(((N)K_n11), ((h1 * t2) + (h2 * t1)))); }
static N s_mh1(const N &a, const N &b, const N &h1, const N &h2) { return s_mh2(a, b, h1, h2, nsub(((N)K_n12), (((N)3ull) * h1)), nsub(((N)K_n13), (((N)3ull) * h2))); }
static N s_mh0(const N &z1, const N &z2, const N &a, const N &b, const N &s1, const N &s2) { return s_mh1(a, b, nsub(((z1 * s1) + ((N)K_n14)), (z2 * s2)), ((z1 * s2) + (z2 * s1))); }
static N s_mha(const N &z1, const N &z2, const N &a, const N &b) { return s_mh0(z1, z2, a, b, nsub(((a * a) + ((N)K_n15)), (b * b)), ((a + a) * b)); }
static N s_mhb(const N &za, const N &zb, const N &old) { return s_mha((za + ((N)K_n3)), (zb + ((N)K_n3)), ((old & ((N)16383ull)) + ((N)K_n16)), ((old >> (int)((N)14ull)) + ((N)K_n16))); }
static N s_mks(const N &za, const N &zb, const N &old) { return ((old == ((N)0ull)) ? s_mks1(za, zb, old, s_off(za), s_off(zb)) : s_mhb(za, zb, old)); }
static N s_s2i(const N &H2, const N &X, const N &Y) { return ((((X + X) * Y) + H2) & ((N)18446744073709551615ull)); }
static N s_stw(const N &a1, const N &a2, const N &b1, const N &b2, const N &c1, const N &c2, const N &y) { return (a1 + ((a2 + ((b1 + ((b2 + ((c1 + ((c2 + (y << (int)((N)14ull))) << (int)((N)14ull))) << (int)((N)14ull))) << (int)((N)14ull))) << (int)((N)14ull))) << (int)((N)14ull))); }
static N s_tk(const N &E) { return (ndiv((s_sqr1(((N)28ull), s_sqr1(((N)28ull), E)) * ((N)105696460800ull)), nsub(((N)2684354560ull), (((N)11ull) * E))) + ((N)1ull)); }
static N s_loN(const N &A, const N &B, const N &o) { return nsub((((((N)24ull) * (A + B)) + (((N)35ull) * (A + nsub(B, A)))) >> (int)((N)6ull)), o); }
static int s_big(const N &C, const N &D, const N &U) { return ((((D * D) * D) * (U * U)) < ((C * C) << (int)((N)130ull))); }
static N s_kpn(const N &k1, const N &k2, const N &h) { return s_mdl(s_adf(k1, h), s_adf(k2, h)); }
static N s_kps(const N &c, const N &E) { return ((c * ((N)16ull)) >> (int)E); }
static N s_esc(const N &n) { return ((n <= ((N)16777216ull)) ? ((N)0ull) : ((n <= ((N)134217728ull)) ? ((N)3ull) : ((n <= ((N)1073741824ull)) ? ((N)6ull) : ((n <= ((N)8589934592ull)) ? ((N)9ull) : ((n <= ((N)68719476736ull)) ? ((N)12ull) : ((n <= ((N)549755813888ull)) ? ((N)15ull) : ((N)18ull))))))); }
static N s_kph(const N &E) { return (((N)35184372088832ull) >> (int)E); }
static N s_rch(const N &dd) { return ndiv(((N)K_n17), dd); }
static N s_rc1(const N &za, const N &dd) { return nsub((((N)137438953472ull) + ndiv((za << (int)((N)46ull)), dd)), s_rch(dd)); }
static N s_rcd(const N &za, const N &zb) { return ((s_adf(za, ((N)549755813888ull)) * s_adf(za, ((N)549755813888ull))) + (s_adf(zb, ((N)549755813888ull)) * s_adf(zb, ((N)549755813888ull)))); }
static N s_rc2(const N &zb, const N &dd) { return nsub((((N)137438953472ull) + s_rch(dd)), ndiv((zb << (int)((N)46ull)), dd)); }
static N s_rcn(const N &l1, const N &l2) { return s_mdl(s_adf(l1, ((N)137438953472ull)), s_adf(l2, ((N)137438953472ull))); }
static N s_ts(const N &E) { return (ndiv((s_sqr1(((N)28ull), s_sqr1(((N)28ull), E)) * ((N)268435456ull)), nsub(((N)268435456ull), E)) + ((N)1ull)); }
static N s_hoR(const N &K1, const N &M1, const N &b, const N &v) { return (((M1 << (int)((N)72ull)) + (K1 * b)) * v); }
static N s_cub(const N &x) { return ((x * x) * x); }
static N s_hoL(const N &S0, const N &K0, const N &M0, const N &P0, const N &a) { return (((S0 << (int)((N)164ull)) + (((K0 * M0) * a) << (int)((N)72ull))) + ((P0 * (a * a)) << (int)((N)20ull))); }
static int s_hoB(const N &S0, const N &K0, const N &K1, const N &M0, const N &M1, const N &P0, const N &a, const N &b, const N &v) { return (((s_hoR(K1, M1, b, v) << (int)((N)328ull)) + 1) <= s_cub(s_hoL(S0, K0, M0, P0, a))); }
