#!/usr/bin/env python3

import os,sys,re
D,T=sys.argv[1],sys.argv[2]; S=f'{D}/src'; F=f'{D}/srcF'
ok={l.split('\t')[0] for l in open(f'{D}/pack/{T}.RC.tsv') if l.split('\t')[1:2]==['OK']}
rows=[l.split('\t')[0] for l in open(f'{S}/{T}.cuts.tsv') if l.strip() and l[0]!='#']
mods={};
for n,leaf in enumerate(rows):
    g=leaf.rsplit('_',1)[0]; mods.setdefault(g,set()).add(f'U0LN.L.{T}_{n//8:04d}')
good={g for g,ms in mods.items() if ms<=ok}
os.makedirs(f'{F}/U0LN/C',exist_ok=True); assert not os.listdir(f'{F}/U0LN/C'), 'srcF/U0LN/C not empty'; kept_mods=[]; drop=[]; keep_th=set()
for M in [l.strip() for l in open(f'{S}/{T}.cells.txt') if l.strip()]:
    L=open(f'{S}/{M.replace(".","/")}.lean').read().split('\n'); head=[]; body=[]; tail=[]; i=0
    isblk=lambda x: x.startswith('theorem ') or x.startswith('/-- hole boxes') or x.startswith('def L_g') or x.startswith('def U_g')
    while i<len(L) and not isblk(L[i]):
        if not (L[i].startswith(f'import U0LN.L.') and L[i][7:] not in ok): head.append(L[i])
        i+=1
    pre=[]
    while i<len(L) and not L[i].startswith('end '):
        if L[i].startswith('/-- hole boxes') or L[i].startswith('def L_g') or L[i].startswith('def U_g'): pre.append(L[i]); i+=1; continue
        if L[i].startswith('theorem '):
            nm=L[i].split()[1]; g=nm.split('_',1)[0]; assert L[i+1].startswith('  ') and L[i+2]=='', (M,nm)
            if g in good or (pre and g not in mods): body+=pre+([''] if pre else [])+L[i:i+3]; keep_th.add(f'{M}.{nm}')
            else: drop.append((f'{M}.{nm}','leaves in files that are not part of the proof' if g in mods else 'no leaves'))
            pre=[]; i+=3
        else: assert L[i]=='', (M,i,L[i][:60]); i+=1
    for l in L[i:]:
        if l.startswith('#print axioms ') and l.split()[2] not in keep_th: continue
        tail.append(l)
    if not body: continue
    p=f'{F}/{M.replace(".","/")}.lean'; assert not os.path.exists(p)
    open(p,'w').write('\n'.join(head+body+tail)); kept_mods.append(M)
open(f'{F}/{T}.cells.txt','w').write(''.join(m+'\n' for m in kept_mods))
ix=[l for l in open(f'{S}/{T}.index.tsv') if l.strip()]
open(f'{F}/{T}.index.tsv','w').write(''.join(l for l in ix if l[0]=='#' or l.split('\t')[4] in keep_th))
open(f'{F}/{T}.dropped.tsv','w').write('# theorem\treason\n'+''.join(f'{a}\t{b}\n' for a,b in drop))
print('CFILTER',T,'groups kept',len(keep_th),'dropped',len(drop),'place modules',len(kept_mods),'light ok',len(ok))
