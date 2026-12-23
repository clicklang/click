import re,os,random,collections
B='/tmp/claude-0/s/559362094638/scratchpad/p3/7724/'
c=collections.Counter(); ex=[]
for l in open(B+'out'):
    f,a,b=l.split()
    if f[0]!='T': continue
    t=open(B+f).read(); m=max([int(x) for x in re.findall(r'(\d+)[ui]64',t)]+[0])
    w={'uint8':1,'int32':4,'uint64':8}[re.search(r'p: (\w+)\*',t).group(1)]
    k='bytes>=2^62' if m*w>=2**62 else 'bytes 2^31..2^62' if m*w>=2**31 else 'bytes<2^31'
    c[(k,a,b)]+=1
    if (a,b)==('0','1'): ex.append((m*w,t))
for k in sorted(c): print(k,c[k])
ex.sort(); print(*(x[1] for x in ex[:3]),sep='')
D='/tmp/claude-0/s/559362094638/scratchpad/p3/7724o/'; os.makedirs(D,exist_ok=True); random.seed(9)
for i in range(240):
    t=random.choice(['uint8','int32','uint64']); lim=random.choice([10,1000,2**31-1,2**31-1])
    s=[random.randrange(lim)*random.choice([1,1,-1]) for _ in range(random.randrange(2,6))]; e=sum(s)
    g=lambda v:(' + %du64'%v if v>=0 else ' - %du64'%-v) if random.random()<.6 else ' + (%di64)'%v if v>=0 else ' - (%di64)'%-v
    k=random.choice('TTF'); d=0 if k=='T' else random.choice([1,-1,2**31,2**32])
    v=random.choice(['',' + i']); pos=random.randrange(len(s)+1) if v else 0
    L=[g(x) for x in s]; L.insert(pos,v)
    open(D+'%s_%d.click'%(k,i),'w').write('theorem t(p: %s*, i: uint64) { ensures p%s == p%s%s; }\n'%(t,''.join(L),g(e+d),v))
