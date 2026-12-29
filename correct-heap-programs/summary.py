import sys,re
t=open(sys.argv[1]).read().split('\n'); ok=0; lost=[]; oth=0
for h,p in zip(t[0::2],t[1::2]):
    n=p.split()
    if h.startswith('TRUE  OK | OK'): ok+=len(n)
    elif h.startswith('<<lost'): lost.append((h[14:],n))
    elif '| OK' in h: print('GAINED',len(n),n[:9],h[:200])
    else: oth+=len(n)
print('both ok',ok,'lost',sum(len(n) for _,n in lost),'refused by both',oth)
for h,n in sorted(lost,key=lambda x:-len(x[1])): print(len(n),h[:int(sys.argv[2])],'\n   ',*n[:14])
