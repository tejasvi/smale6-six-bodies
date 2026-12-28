import os, importlib.util
_s = importlib.util.spec_from_file_location("base_chart", os.path.join(os.path.dirname(os.path.abspath(__file__)), "p1chX_v1.py"))      # the slope matrix comes from this chart
_B = importlib.util.module_from_spec(_s); _s.loader.exec_module(_B)

NV = 7

NAMES = ['a23', 'b', 'a35', 'm2', 'w', 'm3', 'm5']

def F(a23, b, a35, m2, w, m3, m5, v):
    t_0 = m2*m3
    t_1 = v**3
    t_2 = m5*t_1
    t_3 = t_0*t_2
    t_4 = v**5
    t_5 = m5*t_0
    t_6 = m2**2
    t_7 = m5*t_6
    t_8 = m3**3
    t_9 = v**4
    t_10 = v**2
    t_11 = t_10*w
    t_12 = m3**2
    t_13 = m2*v
    t_14 = m2*t_12
    t_15 = t_14*t_9
    t_16 = t_7*t_9
    t_17 = b*t_8
    t_18 = a35*m5
    t_19 = t_17*t_18
    t_20 = b*t_18
    t_21 = t_0*t_20
    t_22 = b*t_12
    t_23 = t_18*t_22
    t_24 = m2**3
    t_25 = a23*b
    t_26 = a23*t_17
    t_27 = m2*t_26
    t_28 = m3*t_25
    t_29 = t_6*t_9
    t_30 = v*w
    t_31 = 2*t_13
    t_32 = 3*w
    t_33 = 3*t_10
    t_34 = 3*t_1
    t_35 = t_1*t_6
    t_36 = a35*t_22*t_7
    t_37 = t_19*w
    t_38 = t_10*t_6
    t_39 = a23*t_22
    t_40 = t_33*w
    t_41 = a35*b
    t_42 = t_11*t_41
    t_43 = b**2
    t_44 = m2*t_43
    t_45 = m5**2
    t_46 = t_1*t_45
    t_47 = 2*t_28
    t_48 = a23**2
    t_49 = t_12*t_43
    t_50 = t_48*t_49
    t_51 = m3*t_48
    t_52 = t_51*t_6
    t_53 = a35**2
    t_54 = m3*t_45*t_53
    t_55 = t_53*v
    t_56 = a23*t_18
    t_57 = 6*t_0
    t_58 = m2*t_56
    t_59 = 2*t_0
    t_60 = w**3
    t_61 = w**2
    t_62 = 3*t_61
    t_63 = t_41*t_59
    t_64 = t_49*t_53
    t_65 = t_55*t_62
    return [3*a23*b*m2*t_1*t_12 + 3*a23*b*m2*t_1*t_8 + a23*b*m2*t_12*v + a23*b*m2*t_8*v + a23*b*m3*t_1*t_24 + a23*b*m3*t_1*t_6 + 4*a23*b*t_1*t_12*t_6 + a23*b*t_12*t_24*v + 2*a23*b*t_12*t_6*v + a23*b*t_6*t_8*v + 2*a35*b*m2*m3*m5*t_1*w + 2*a35*b*m2*m3*m5*t_9 + 3*a35*b*m2*m5*t_10*t_12 + a35*b*m2*m5*t_10*t_8*w + a35*b*m2*m5*t_10*t_8 + a35*b*m2*m5*t_12*t_9 + a35*b*m2*m5*t_8*w + a35*b*m2*m5*t_8 + a35*b*m3*m5*t_1*t_6*w + a35*b*m3*m5*t_6*t_9 + 3*a35*b*m5*t_1*t_12*w + a35*b*m5*t_10*t_12*t_6*w + a35*b*m5*t_10*t_12*t_6 + a35*b*m5*t_10*t_12 + 3*a35*b*m5*t_10*t_8*w + 3*a35*b*m5*t_10*t_8 + 3*a35*b*m5*t_12*t_9 + a35*b*m5*t_12*v*w + a35*b*m5*t_8*w + a35*b*m5*t_8 + 2*m2*m3*m5*t_1*w + 2*m2*m3*m5*t_9 + 2*m2*m5*t_1*t_12 + 2*m2*m5*t_10*t_12*w + m3*m5*t_1*t_6 + m3*m5*t_10*t_24*w - m3*t_16 - m3*t_20*t_35 - m3*t_42*t_7 + m5*t_1*t_24*w + m5*t_1*t_6*w + m5*t_10*t_12*t_6*w - m5*t_10*t_14 - m5*t_12*t_13*w - m5*t_15 + m5*t_6*t_9 - t_1*t_19 - t_1*t_21 - t_1*t_37 - t_10*t_24*t_39 - t_11*t_21 - t_11*t_5 - t_12*t_30*t_7 - t_13*t_23 - t_14*t_2*w - t_14*t_20*t_34 - t_14*t_25*t_33 - t_15*t_25 - t_16*w - t_19*t_31 - t_19*t_32*v - 3*t_19*v - t_21*t_4 - t_21*t_9*w - t_23*t_34 - t_23*t_4 - t_23*t_40 - t_23*t_9*w - t_24*t_28*t_9 - t_26*t_38 - t_27*t_33 - t_27*t_9 - t_28*t_29 - 2*t_29*t_39 - t_3 - t_30*t_36 - t_31*t_37 - t_36*v - 4*t_38*t_39 - t_4*t_5 - t_4*t_7 - t_5*t_9*w, m2*t_46 - m5*t_47*t_9 + t_1*t_12*t_44*t_48 + t_1*t_50 + t_2*t_47 + 2*t_25*t_3 - t_44 - t_45*t_9 + t_46 - t_50*t_9, 6*a23*a35*m2*m3*m5*t_10 + 2*a23*a35*m2*m3*m5 + 6*a23*a35*m2*m5*t_1 + 2*a23*a35*m2*m5*v + m3*t_1*t_45*t_53 + m3*t_1*t_48*t_6 + 3*m3*t_45*t_53*v + 3*m3*t_48*t_6*v - m3 - t_1*t_56*t_59 + 3*t_10*t_45*t_53 + 3*t_10*t_48*t_6 - 6*t_10*t_58 - t_33*t_52 - t_33*t_54 - 3*t_35*t_48 + t_45*t_53*t_9 - t_45*t_55 - 3*t_46*t_53 + t_48*t_6*t_9 - t_48*t_6*v - t_52 - t_54 - t_56*t_57*v - 2*t_58*t_9, m3*t_48 - t_0 - t_13*t_48 - t_51*v, t_1*t_63 + t_1*t_64 + t_35 + t_40*t_6 + t_40*t_64 + t_41*t_57*t_61*v + t_42*t_57 - t_43 + t_49*t_65 + t_6*t_60 + t_6*t_62*v + t_60*t_63 + t_60*t_64, -t_44 + t_60*v - t_60, -m3 - t_32*t_55 - t_53*t_60*v - t_55 - t_65]

def J(a23, b, a35, m2, w, m3, m5, v):
    Jb = _B.J(a23, b, a35, v, w, m3, m5, m2)
    Fcb = _B.Fc(a23, b, a35, v, w, m3, m5, m2)
    o = list(Jb)
    for j in range(7): o[j * 7 + 3] = Fcb[j]
    return o

def Fc(a23, b, a35, m2, w, m3, m5, v):
    Jb = _B.J(a23, b, a35, v, w, m3, m5, m2)
    return [Jb[j * 7 + 3] for j in range(7)]
