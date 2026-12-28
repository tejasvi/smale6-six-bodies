#!/usr/bin/env python3
# t2sides_v2.py T_FILE STEM OUT.sides : the tubes of gk_t1's T lines as sides of the engine: name STEM:id:form:path:root+degree (the same name = the same box and tube in every round), chart of the form, S and N, leaf 0
import sys
CH = dict(HZ='mix2_face_GZ_k3_S', NZ1='mix1_face_MZ_k3_S_conj', NZ2='mix3_face_MZ_k3_S_conj', GZ='mix2_face_GZ_k3_S', MZ1='mix1_face_MZ_k3_S_conj', MZ1S='mix1_face_MZ_k3_S_conj', MZ2='mix3_face_MZ_k3_S_conj', MZ2S='mix3_face_MZ_k3_S_conj'); n = k = 0
with open(sys.argv[3], 'w') as g:
    for l in open(sys.argv[1]):
        if not l.startswith('T '): continue
        a = l.rstrip('\n').split('|'); w = a[0].split(); n += 1
        for t in a[3].split(';'):
            t = t.split()
            if not t: continue
            pa, rt, v = t[0], t[1], [int(x) for x in t[2:]]; assert len(v) == 60; pc, hb, c, r, V = v[:3], v[3:6], v[6:18], v[18:24], v[24:]
            z = pc + hb + c + r + r + V + [max(0, pc[i] - hb[i]) for i in range(3)] + [pc[i] + hb[i] for i in range(3)]
            for sd in 'SN': g.write('%s:%s:%s:%s:%s %s %s 0 %s\n' % (sys.argv[2], w[1], w[2], pa, rt + w[3], CH[w[2]], sd, ' '.join(map(str, z)))); k += 1
print(sys.argv[2], 'certificates', n, 'sides', k)
