#!/usr/bin/env python3

import os,sys
D,T,EX=sys.argv[1:4]; S=f'{D}/src'; F=f'{D}/srcF'; X=f'{D}/srcX'
ok={l.split('\t')[0] for l in open(f'{D}/pack/{T}.RC.tsv') if l.split('\t')[1:2]==['OK']}|{l.strip() for l in open(EX) if l.strip()}
rows=[l.split('\t')[0] for l in open(f'{S}/{T}.cuts.tsv') if l.strip() and l[0]!='#']; mods={}
for n,leaf in enumerate(rows): mods.setdefault(leaf.rsplit('_',1)[0],set()).add(f'U0LN.L.{T}_{n//8:04d}')
had={l.split('\t')[4].rsplit('.',1)[1].split('_',1)[0] for l in open(f'{F}/{T}.index.tsv') if l.strip() and l[0]!='#'}
new={g for g,ms in mods.items() if ms<=ok and g not in had}
os.makedirs(f'{X}/U0LN/C',exist_ok=False); out=[]; ren={}
for M in [l.strip() for l in open(f'{S}/{T}.cells.txt') if l.strip()]:
    L=open(f'{S}/{M.replace(".","/")}.lean').read().split('\n'); M2=M+'x'; head=[]; body=[]; tail=[]; i=0; th=[]
    while i<len(L) and not L[i].startswith('theorem '):
        l=L[i]
        if l.startswith('import U0LN.L.') and l[7:] not in ok: i+=1; continue
        head.append(l.replace(f'namespace {M}',f'namespace {M2}') if l==f'namespace {M}' else l); i+=1
    while i<len(L) and not L[i].startswith('end '):
        if L[i].startswith('theorem '):
            nm=L[i].split()[1]; assert L[i+1].startswith('  ') and L[i+2]=='', (M,nm)
            if nm.split('_',1)[0] in new: body+=L[i:i+3]; th.append(nm); ren[f'{M}.{nm}']=f'{M2}.{nm}'
            i+=3
        else: assert L[i]=='', (M,i); i+=1
    if not body: continue
    tail=[f'end {M2}','']+[f'#print axioms {M2}.{nm}' for nm in th]
    p=f'{X}/{M2.replace(".","/")}.lean'; assert not os.path.exists(p); open(p,'w').write('\n'.join(head+body+tail)+'\n'); out.append(M2)
open(f'{X}/{T}x.cells.txt','w').write(''.join(m+'\n' for m in out))
ix=[l for l in open(f'{S}/{T}.index.tsv') if l.strip() and l[0]!='#']
o=['# name\tclass\tleaves\topen\ttheorem\tlo40_0\tlo40_1\tlo40_2\thi40_0\thi40_1\thi40_2\n']
for l in ix:
    f=l.rstrip('\n').split('\t')
    if f[4] in ren: f[4]=ren[f[4]]; o.append('\t'.join(f)+'\n')
open(f'{X}/{T}x.index.tsv','w').write(''.join(o))
print('CFIX',T,'new groups',len(ren),'place modules',len(out))
