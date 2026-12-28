DEF = '''s12 = d12*d12
s13 = d13*d13
s23 = d23*d23
s25 = d25*d25
s35 = d35*d35
w12 = (m1*m2)*((c12*s12)*(o2*o2)) | b.w12
w13 = (m1*m3)*((c13*s13)*(o3*o3)) | b.w13
w15 = m1*m5 | b.w15
w23 = (m2*m3)*((c23*s23)*(x23*x23)) | b.w23
w25 = (m2*m5)*((c25*s25)*(x2*x2)) | b.w25
w35 = (m3*m5)*((c35*s35)*(x3*x3)) | b.w35
qx = (m3*x3)*inv(3) | b.qx
S1 = qx*(m1*dc1) | b.S1
S5 = qx*(m5*dc5) | b.S5
S2 = qx*(((2 + m1*c12) + (m2 + m3)*c23) + m5*c25) | b.S2
S3 = -(qx*(((2 + m1*c13) + (m2 + m3)*c23) + m5*c35)) | b.S3
S12 = qx*(((2 + m1*c13) + (m2 + m3)*c23) + m5*c25) | b.S12
S13 = -(qx*(((2 + m1*c12) + (m2 + m3)*c23) + m5*c35)) | b.S13
S15 = qx*(m1*dc1 + m5*dc5) | b.S15
F2 = m2*x2
F3 = m3*x3
e12 = (m1*m2)*d12
e13 = (m1*m3)*d13
e23 = (m2*m3)*d23
e25 = (m2*m5)*d25
e35 = (m3*m5)*d35
Ms = (m1 + m2) + m3 | b.Ms
Wt = Ms + m5
h12 = (c12*s12)*(A2*A2) | b.h12
h13 = (c13*s13)*(A3*A3) | b.h13'''
REL = '''iA2 = o2*s12 | (1 - b.y2)⁻¹ | inv_of b.d12 B.p12
iA3 = o3*s13 | (1 - b.y3)⁻¹ | inv_of b.d13 B.p13
iDy = x23*s23 | (b.y2 - b.y3)⁻¹ | inv_of b.d23 B.p23
iy2 = x2*s25 | (b.y2)⁻¹ | inv_of b.e B.p25
iy3 = x3*s35 | (b.y3)⁻¹ | inv_of b.f B.p35
u12 = (-z2)*(A2*s12) | -(z2 b) / (1 - b.x2) | div_of (-(z2 b)) B.p12
u13 = (-x3)*(A3*s13) | -b.x3 / (1 - b.x3) | div_of (-b.x3) B.p13
u23 = (z2 - x3)*(Dy*s23) | (z2 b - b.x3) / (b.x2 - b.x3) | div_of (z2 b - b.x3) B.p23
u25 = z2*(y2*s25) | z2 b / b.x2 | div_of (z2 b) B.p25'''
nets = {3: dict(wab='w12', wac='w15', wbc='w25', waf='w13', wbf='w23', wcf='w35', yab='A2', yac='1', ybc='y2', yaf='A3', ybf='Dy', ycf='-y3', iyab='iA2', iybc='iy2', iyaf='iA3', iybf='iDy', iycf='-iy3', Fa='m1', Fb='F2', Fc='0', Ff='F3', Fab='-F3', Faf='-F2', Ka='S1', Kb='S2', Kc='S5', Kf='S3', Kab='S12', Kaf='S13',
        eab='e12', eac='w15', ebc='e25', eaf='e13', ebf='e23', ecf='e35', uab='u12', uac='0', ubc='u25', uaf='u13', ubf='u23', ucf='1'),
    2: dict(wab='w13', wac='w15', wbc='w35', waf='w12', wbf='w23', wcf='w25', yab='A3', yac='1', ybc='y3', yaf='A2', ybf='-Dy', ycf='-y2', iyab='iA3', iybc='iy3', iyaf='iA2', iybf='-iDy', iycf='-iy2', Fa='m1', Fb='F3', Fc='0', Ff='F2', Fab='-F2', Faf='-F3', Ka='S1', Kb='S3', Kc='S5', Kf='S2', Kab='S13', Kaf='S12',
        eab='e13', eac='w15', ebc='e35', eaf='e12', ebf='e23', ecf='e25', uab='u13', uac='0', ubc='1', uaf='u12', ubf='u23', ucf='u25'),
    1: dict(wab='w23', wac='w35', wbc='w25', waf='w13', wbf='w12', wcf='w15', yab='-Dy', yac='y3', ybc='y2', yaf='-A3', ybf='-A2', ycf='-1', iyab='-iDy', iybc='iy2', iyaf='-iA3', iybf='-iA2', iycf='-1', Fa='F3', Fb='F2', Fc='0', Ff='m1', Fab='-m1', Faf='-F2', Ka='S3', Kb='S2', Kc='S5', Kf='S1', Kab='-S15', Kaf='S13',
        eab='e23', eac='e35', ebc='e25', eaf='e13', ebf='e12', ecf='w15', uab='u23', uac='1', ubc='u25', uaf='u13', ubf='u12', ucf='0')}
RL = 0
