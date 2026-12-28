0

FB = 'r2 r3 r50 j0 c12 c13 c23 c25 c35 d12 d13 d23 d25 d35 x2 x3 y2 y3 o2 o3 x23 A2 A3 Dy Y10 z2 a2 a3 dc1 dc5'.split()
DB = '''s12 = d12*d12
s13 = d13*d13
s23 = d23*d23
s25 = d25*d25
s35 = d35*d35
g1 = -(r2*(c12*o2) + r3*(c13*o3)) # x row 1: r5 - j
g2 = c12*o2 - r3*(c23*x23) # x row 2: c25 x2 r5 - x2 j
g3 = c13*o3 + r2*(c23*x23) # x row 3: c35 x3 r5 - x3 j
g4 = -((r2*(c12*A2) + (1 + r3)*(c13*A3)) + r2*(c23*Dy)) # y rows 1 - 3: (1 - c35 y3) r5 - A3 j
h2 = c25*x2
h3 = c35*x3
h4 = 1 - c35*y3
D2 = h2 - x2
D3 = h3 - x3
D4 = h4 - A3
r5a = bsi(r50, D2, g2 - g1*x2)
r5b = bsi(r5a, D3, g3 - g1*x3)
r5 = bsi(r5b, D4, g4 - g1*A3) # m5 / m1
ja = bsi(j0, D2, g2 - h2*g1)
jb = bsi(ja, D3, g3 - h3*g1)
j = bsi(jb, D4, g4 - h4*g1) # 1 / m1
m1 = inv(j)
Y1a = bst(Y10, ((r2*(c12*A2) + r3*(c13*A3)) + r5)*m1 - 1)
Y1 = bst(Y1a, ((r3*(c23*Dy) - c12*A2) + r5*(c25*y2))*m1 - y2)
Yr = bst(((r5*Y1 + (Y1 + 1)) + r2*(Y1 + y2)) + r3*(Y1 + y3), r5*(Y1 + ((1 + r2*(c25*y2)) + r3*(c35*y3))*m1)) # Yc / m1
r23 = r2*r3
r25 = r2*r5
r35 = r3*r5
w12 = r2*((c12*s12)*(o2*o2))
w13 = r3*((c13*s13)*(o3*o3))
w23 = r23*((c23*s23)*(x23*x23))
w25 = r25*((c25*s25)*(x2*x2))
w35 = r35*((c35*s35)*(x3*x3))
qx = (r3*x3)*inv(3)
k0 = (j + j) + (r2 + r3)*c23
S1 = qx*dc1
S5 = qx*(r5*dc5)
S2 = qx*((k0 + c12) + r5*c25)
S3 = -(qx*((k0 + c13) + r5*c35))
S12 = qx*((k0 + c13) + r5*c25)
S13 = -(qx*((k0 + c12) + r5*c35))
S15 = qx*(dc1 + r5*dc5)
F2 = j*(r2*x2)
F3 = j*(r3*x3)
e12 = r2*d12
e13 = r3*d13
e23 = r23*d23
e25 = r25*d25
e35 = r35*d35
Ms = (1 + r2) + r3
Wt = Ms + r5
h12 = (c12*s12)*(A2*A2)
h13 = (c13*s13)*(A3*A3)
iA2 = o2*s12
iA3 = o3*s13
iDy = x23*s23
iy2 = x2*s25
iy3 = x3*s35
u12 = (-z2)*(A2*s12)
u13 = (-x3)*(A3*s13)
u23 = (z2 - x3)*(Dy*s23)
u25 = z2*(y2*s25)
eu3 = (z2*r2)*(j*(Y1 + y2) - r3*(c23*Dy)) # sum e u over the bodies 1, 2, 5
eu2 = (x3*r3)*(j*(Y1 + y3) + r2*(c23*Dy)) # over 1, 3, 5
eu1 = (z2*r2)*(j*(Y1 + y2) + c12*A2) + (x3*r3)*(j*(Y1 + y3) + c13*A3) # over 2, 3, 5'''

FN = 'wab wac wbc waf wbf wcf yab yac ybc yaf ybf ycf iyab iyac iybc iyaf iybf iycf Fa Fb Fc Ff Fab Faf Fac Ka Kb Kc Kf Kab Kaf Kac eab eac ebc eaf ebf ecf uab uac ubc uaf ubf ucf euc'.split()
DN = '''p1 = wab*wcf
p2 = wac*wbf
p3 = waf*wbc
tabc = (wab*wac + wab*wbc) + wac*wbc
tabf = (wab*waf + wab*wbf) + waf*wbf
tacf = (wac*waf + wac*wcf) + waf*wcf
tbcf = (wbc*wbf + wbc*wcf) + wbf*wcf
fac = ((Fa*tbcf + Fab*p1) + Faf*p3) - Fc*tabf
fab = ((Fa*tbcf + Fac*p2) + Faf*p3) - Fb*tacf
fbc = ((Fb*tacf + Fab*p1) - Fac*p2) - Fc*tabf
T = bst(bst(fac*iyac, fab*iyab), fbc*iybc) # tree sum
iT = inv(T)
qac = (((Ka*tbcf + Kab*p1) + Kaf*p3) - Kc*tabf)*iT
qab = (((Ka*tbcf + Kac*p2) + Kaf*p3) - Kb*tacf)*iT
qaf = (((Ka*tbcf + Kab*p1) + Kac*p2) - Kf*tabc)*iT
qbc = (((Kb*tacf + Kab*p1) - Kac*p2) - Kc*tabf)*iT
qbf = (((Kb*tacf + Kab*p1) - Kaf*p3) - Kf*tabc)*iT
qcf = (((Kc*tabf + Kac*p2) - Kaf*p3) - Kf*tabc)*iT
Pac = qac
al = qac*iyac # slope of the cluster
Nb = (wab + wbc) + wbf
Nf = (waf + wcf) + wbf
kb = Kb - al*Fb
kf = Kf - al*Ff
det = Nb*Nf - wbf*wbf
rb = (Nf*kb + wbf*kf)*inv(det)
cab = al*yab - rb
cbc = al*ybc + rb
Pab = bst(qab, cab)
Pbc = bst(qbc, cbc)
ccf = -((Kf + (waf*Pac + wbf*Pbc))*inv(Nf)) # the far body from its own node
Pcf = bst(qcf, ccf)
Paf = bst(qaf, Pac + ccf)
Pbf = bst(qbf, Pbc + ccf)
vab = Pab*iyab
vac = al
vbc = Pbc*iybc
vaf = Paf*iyaf
vbf = Pbf*iybf
vcf = Pcf*iycf
tab = eab*((uab*uab)*(5*uab + 3*vab) + (vab*vab)*(3*uab + 5*vab))
tac = eac*((uac*uac)*(5*uac + 3*vac) + (vac*vac)*(3*uac + 5*vac))
tbc = ebc*((ubc*ubc)*(5*ubc + 3*vbc) + (vbc*vbc)*(3*ubc + 5*vbc))
taf = eaf*((uaf*uaf)*(5*uaf + 3*vaf) + (vaf*vaf)*(3*uaf + 5*vaf))
tbf = ebf*((ubf*ubf)*(5*ubf + 3*vbf) + (vbf*vbf)*(3*ubf + 5*vbf))
tcf = ecf*((ucf*ucf)*(5*ucf + 3*vcf) + (vcf*vcf)*(3*ucf + 5*vcf))
Cd = (tab + tac) + tbc
xab = eab*uab
xbc = ebc*ubc
xac = eac*uac
zab = xab*uab
zbc = xbc*ubc
zac = xac*uac
euu = (zab + zbc) + zac
ga = Fa - waf*yaf
gb = Fb - wbf*ybf
Ec = yac*ga + ybc*gb # energy of the cluster
dab = -(rb*iyab)
dbc = rb*iybc
rb2 = rb*rb
s1 = rb*gb
s2 = rb2*(wab + wbc)
s3 = (rb2*rb)*(wbc*iybc - wab*iyab)
eu = bst((xab + xbc) + xac, euc)
nab = xab*dab
nbc = xbc*dbc
eud = nab + nbc
eudd = nab*dab + nbc*dbc
euud = zab*dab + zbc*dbc
euuu = (zab*uab + zbc*ubc) + zac*uac
al2 = al*al
Cc = ((al2*al)*(5*Ec) + (15*(al2*s1) + 3*(al2*eu))) + (al*((15*s2 + 6*eud) + 3*euu) + (((5*s3 + 3*eudd) + 3*euud) + 5*euuu))
C0 = bst(Cd, Cc) + ((taf + tbf) + tcf) # pair sum of cubes
Qd = euu - ((eab*(vab*vab) + eac*(vac*vac)) + ebc*(vbc*vbc))
Qc = (euu - al2*Ec) - (2*(al*s1) + s2)
Q = bst(Qd, Qc) + ((eaf*(uaf*uaf - vaf*vaf) + ebf*(ubf*ubf - vbf*vbf)) + ecf*(ucf*ucf - vcf*vcf)) # pair sum of squares'''
CLUS = ['det', 'rb', 'cab', 'cbc', 'ccf']

FA = 'r2 r3 r5 j m1 Ms Wt z2 x3 c12 c13 h12 h13 P12 P13 P15 C0 Q Y1 Yr y2 y3 A3 Dy a2 a3 o3 x23'.split(); LAB = 'r3 ep ep3 sb sc al ze rK'.split()
DA = '''a22 = a2*a2
a23 = a22*a2
a32 = a3*a3
a33 = a32*a3
W1 = 1 - R3
W2 = ((1 - ep*R3)*sb)*a23
W3 = ((1 - ep3*R3)*sc)*a33
w = W2 - W1
om = 1 - (rK*rK)*ze
al2 = al*al
cc = al2*al
iQ = inv(Q)
V = Yr - cc*(r5*Y1)
jj = j + j
ML = (r2*(c12*P12 - 3*(h12*z2)) + r3*(c13*P13 - 3*(h13*x3))) + r5*P15
e1 = ML + jj*P15
l1 = Ms*ML + jj*(r2*P12 + r3*P13)
q1 = (r2*(W2*a22))*(z2*z2) + (r3*W3)*x3
f2 = sb*(r2*a2)
f3 = sc*(r3*a3)
U = bst((1 + f2) + f3, R3*((1 + ep*f2) + ep3*f3))
o3a = o3*a32
e2a = ((sb*(r2*a23))*a32)*x23
S = ((U*a32 - o3a) - e2a) + (rK*ze)*(U*a32 - R3*(o3a + ep*e2a))
d2 = f2*Dy
Yp = Y1 + y3
fY = ((U*Yp + A3) + d2) + rK*(U*Yp + R3*(A3 + ep*d2))
k5 = (cc - 1)*r5
wn = w*iQ
GA = (j*V)*(9*(iQ*q1) - (wn*iQ)*C0)
GB = 9*(k5*W1 - Ms*W1) - 3*(wn*(k5*e1 - l1))
G9 = om*(GA - GB) - 9*((1 + rK)*S)
bh = -(3*((om*V)*(Q*inv(w*w))))
Wt2 = Wt*Wt
Wt3 = Wt2*Wt
m14 = (m1*m1)*(m1*m1)
b = m1*(bh*inv(al2))
V3 = m14*((r5*cc)*Wt3)
V4 = m14*((1 + rK)*(Wt2*Wt2))
T0 = 9*(bh*(Yr*U))
T1 = 9*(bh*(fY*Wt))
T2 = -(9*(m1*((r5*cc)*(S*Wt2))))
T3 = m1*(G9*Wt3)'''
_K = {'1': 'S1', '2': 'S2', '3': 'S3', '5': 'S5', '12': 'S12', '13': 'S13', '15': 'S15', '35': '-S12', '25': '-S13', '23': '-S15'}; _F = {'1': 'j', '2': 'F2', '3': 'F3', '5': '0', '12': '-F3', '13': '-F2', '15': 'j', '35': 'F3', '25': 'F2', '23': '-j'}
_w = {'12': 'w12', '13': 'w13', '15': 'r5', '23': 'w23', '25': 'w25', '35': 'w35'}; _y = {'12': 'A2', '13': 'A3', '15': '1', '23': 'Dy', '25': 'y2', '35': 'y3'}; _i = {'12': 'iA2', '13': 'iA3', '15': '1', '23': 'iDy', '25': 'iy2', '35': 'iy3'}; _e = {'12': 'e12', '13': 'e13', '15': 'r5', '23': 'e23', '25': 'e25', '35': 'e35'}; _u = {'12': 'u12', '13': 'u13', '15': '0', '23': 'u23', '25': 'u25', '35': '1'}
def net(f, b):
    0
    a, c = [z for z in '1235' if z not in (f, b)]; n = dict(a=a, b=b, c=c, f=f); key = lambda p, q: p+q if p < q else q+p; neg = lambda s: s[1:] if s[0] == '-' else (s if s == '0' else '-'+s); d = {}
    for p, q in (('a', 'b'), ('a', 'c'), ('b', 'c'), ('a', 'f'), ('b', 'f'), ('c', 'f')):
        k = key(n[p], n[q]); s = n[p] < n[q]; d['w'+p+q] = _w[k]; d['y'+p+q] = _y[k] if s else neg(_y[k]); d['iy'+p+q] = _i[k] if s else neg(_i[k]); d['e'+p+q] = _e[k]; d['u'+p+q] = _u[k]
    for p in 'abcf': d['F'+p] = _F[n[p]]; d['K'+p] = _K[n[p]]
    for q in 'bfc': d['Fa'+q] = _F[key(n['a'], n[q])]; d['Ka'+q] = _K[key(n['a'], n[q])]
    d['euc'] = {'3': 'eu3', '2': 'eu2', '1': 'eu1'}[f]; P = {}
    for t in ('12', '13', '15'):
        for p, q in (('a', 'b'), ('a', 'c'), ('b', 'c'), ('a', 'f'), ('b', 'f'), ('c', 'f')):
            if n[p]+n[q] == t: P['P'+t] = 'P'+p+q
            elif n[q]+n[p] == t: P['P'+t] = '-P'+p+q
    return d, P
