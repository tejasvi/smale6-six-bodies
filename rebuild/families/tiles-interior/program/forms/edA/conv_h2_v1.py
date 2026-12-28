import os, sys

R = [('GBC146C1BT.RQ.rootQ PTMQ.E10 PTMQ.E10P ', 'GBC146C1BT.RQ.rootQ2 PTMQ.E10 GBC146C1BT.UQ.fc10 '), ('GBC146C1BT.RQ.tileH_ok (', 'GBC146C1BT.RQ.tileH_ok2 ('), ('GBC146C1BT.RQ.rootQ_pins ', 'GBC146C1BT.RQ.rootQ2_pins ')]
P = 'theorem PINX_ok : PTMQ.pinChk PTMQ.E6 PTMQ.E6P 126 5 PINX = true := '

def main():
    fs = sys.argv[1:]; pend = '--pending' in fs; fs = [f for f in fs if f != '--pending']; nf = ch = c = 0
    for f in fs:
        nf += 1
        if pend and os.path.exists(f[:-5] + '.ok'):
            continue
        t = open(f).read(); n = [t.count(a) for a, _ in R]
        if n[0] == 0 or len(set(n)) != 1:
            continue
        t2 = t
        for a, b in R:
            t2 = t2.replace(a, b)
        t2 = 'import GBC146C1BT.RootQV2\n' + t2.replace(P + 'by decide +kernel', P + 'GBC146C1BT.RQ.pin6_of (by decide +kernel)')
        if not os.path.exists(f + '_old'):
            open(f + '_old.part', 'w').write(t); os.replace(f + '_old.part', f + '_old')
        open(f + '.part', 'w').write(t2); os.replace(f + '.part', f); ch += 1; c += n[0]
    print('CONVH2 files %d changed %d cells %d' % (nf, ch, c))

main()
