import sys, re
for f in sys.argv[1:]:
    s=open(f).read(); need=sorted(set(re.findall(r'(HPBE\.\w+c\d+)\.C\d+\.(?:L|o)',s))); have=set(re.findall(r'^import (\S+)',s,re.M)); add=[m for m in need if m not in have]
    if add: s='\n'.join('import '+m for m in add)+'\n'+s; open(f,'w').write(s)
    print(f.split('/')[-1],'added',len(add))
