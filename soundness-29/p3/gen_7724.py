import random,os
B='/tmp/claude-0/s/559362094638/scratchpad/p3/7724/'; os.makedirs(B,exist_ok=True)
random.seed(5); W={'uint8':1,'int32':4,'uint64':8}
def off(rng,w):
    # one step: text, exact elements
    k=rng.randrange(6); big=2**(64-{1:0,4:2,8:3}[w])
    n=rng.choice([big//2,big//4,big//8,big//4+rng.randrange(3),rng.randrange(1,9),big//2-1,2**31,2**32])
    if n>=2**64: n=2**62
    if k<4: return ' + %du64'%n if n<2**64 else '',n
    if k==4 and n<2**63: return ' + (%di64)'%n,n
    if n<2**63: return ' - %du64'%n,-n
    return ' + %du64'%n,n
i=0; idx=[]
for t,w in W.items():
  M=2**64//w
  for r in range(260):
    st=[off(random,w) for _ in range(random.randrange(2,6))]; s=sum(x[1] for x in st)
    var=random.choice(['',' + i',' + i']); vv=random.choice(['',' + i']) if 0 else var
    # rhs exact sum + delta where delta in {0, M, -M, 1}
    kind=random.choice(['T','F','F','F']); d=0 if kind=='T' else random.choice([M,-M,1,2*M,M//2])
    e=s+d
    # express e with one or several constants under 2^63
    rest=[]; a=abs(e); sg=' + ' if e>=0 else ' - '
    while a>0:
        c=min(a,2**62-1 if w==1 else 2**62//w); rest.append(sg+'%du64'%c); a-=c
        if len(rest)>8: break
    if a>0: continue
    lhs='p'+''.join(x[0] for x in st); 
    if random.random()<.5: lhs='p'+var+''.join(x[0] for x in st); rhs='p'+var+''.join(rest)
    else: lhs='p'+''.join(x[0] for x in st)+var; rhs='p'+''.join(rest)+var
    form=random.randrange(3)
    if form==0: body='theorem t(p: %s*, i: uint64) { ensures %s == %s; }'%(t,lhs,rhs)
    elif form==1: body='theorem t(p: %s*, q: %s*, i: uint64) { requires q == %s; ensures q == %s; }'%(t,t,lhs,rhs)
    else: body='theorem t(p: %s*, i: uint64) { ensures %s == %s and %s == %s; }'%(t,rhs,lhs,lhs,rhs)
    open(B+'%s_%d.click'%(kind,i),'w').write(body+'\n'); i+=1
print(i)
