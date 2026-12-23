import random,os,itertools,sys
exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
rnd=random.Random(int(sys.argv[1])); N=0; OUT=sys.argv[3]
def loc(): 
    r=rnd.random(); k=rnd.randrange(2)
    if r<.4: return ('c',rnd.randrange(4))
    if r<.5: return ('i',k)
    if r<.7: return ('p',k)
    if r<.85: return ('j',k)
    return ('q',k)
def lv(l,A):
    t,k=l
    return {'c':'%s[%d]'%(A,k),'i':'%s[i + %d]'%(A,k) if k else A+'[i]','j':'%s[j + %d]'%(A,k) if k else A+'[j]','p':'p[%d]'%k,'q':'q[%d]'%k}[t]
def spec(l,A):
    t,k=l
    return {'c':'%s[%d]'%(A,k),'i':'(%s + i)[%d]'%(A,k),'p':'(%s + i)[%d]'%(A,k),'j':'(%s + j)[%d]'%(A,k),'q':'(%s + j)[%d]'%(A,k)}[t]
def ix(l,e): t,k=l; return k+{'c':0,'i':e['i'],'p':e['i'],'j':e['j'],'q':e['j']}[t]
def stm(d,A):
    r=rnd.random()
    if d and r<(1 if d==2 else .15): 
        return ('if',rnd.choice('cd'),[stm(d-1,A) for _ in range(rnd.choice((1,1,1,2)))],[stm(d-1,A) for _ in range(rnd.choice((0,1,1,1,2)))])
    if r<.2: return ('fill',)
    return ('w',loc(),rnd.randrange(50,90))
def txt(s,A):
    if s[0]=='w': return '%s = %d;'%(lv(s[1],A),s[2])
    if s[0]=='call': return 'set(&%s);'%lv(s[1],A)
    if s[0]=='fill': return 'fill(%s);'%A
    return 'if (%s > 0) { %s }%s'%(s[1],' '.join(txt(x,A) for x in s[2]),' else { %s }'%' '.join(txt(x,A) for x in s[3]) if s[3] else '')
def ns(l): return 2 if l[0] in 'ij' and l[1] else 1
def prf(s):
    if s[0]=='fill': return 'step(); '
    if s[0]=='w': return 'step(); '*ns(s[1])
    return 'branch { true => { %s } false => { %s } } '%(''.join(map(prf,s[2])),''.join(map(prf,s[3])))
def run(s,e,m):
    if s[0]=='w': m[ix(s[1],e)]=s[2]
    elif s[0]=='call': m[ix(s[1],e)]=99
    elif s[0]=='fill': m[:]=[98]*4
    else: [run(x,e,m) for x in (s[2] if e[s[1]]>0 else s[3])]

CS=[('c',k) for k in range(4)]; PS=[('p',0),('p',1),('q',0)]; n=0; cnt={'T':0,'F':0}
W=lambda l:('w',l,rnd.randrange(50,90))
def shapes(x,y):
    I=lambda c,a,b:('if',c,a,b)
    yield 'plain',[I('c',[W(x)],[W(y)])]
    yield 'flip',[I('c',[W(y)],[W(x)])]
    yield 'nest',[I('c',[I('d',[W(x)],[W(y)])],[W(y)])]
    yield 'nest2',[I('c',[I('d',[W(x)],[])],[W(y)])]
    yield 'nest3',[I('c',[I('d',[W(y)],[])],[W(x)])]
    yield 'pre',[W(y),I('c',[W(x)],[])]
    yield 'pre2',[W(x),I('c',[W(y)],[])]
    yield 'post',[I('c',[W(x)],[]),W(y)]
    yield 'post2',[I('c',[W(y)],[]),W(x)]
    yield 'two',[I('c',[W(x)],[]),I('d',[W(y)],[])]
    yield 'two2',[I('c',[W(y)],[]),I('d',[W(x)],[])]
    yield 'both',[I('c',[W(x),W(y)],[W(y)])]
    yield 'empty',[I('c',[W(x)],[W(y)]),I('d',[W(y)],[])]
for A in 'ga':
  for x in CS+[('q',1)]:
    for y in PS:
      for r in (('p',0),('p',1),('q',0),('q',1),('c',1)):
        for nm,b in shapes(x,y):
          if rnd.random()>float(sys.argv[2]): continue
          ok=True
          for c,d,i,j in itertools.product((0,1),(0,1),range(3),range(3)):
            m=[1,2,3,4]; e=dict(c=c,d=d,i=i,j=j); o=m[ix(r,e)]; [run(z,e,m) for z in b]; ok&=(m[ix(r,e)]==o)
          n+=1; k='T' if ok else 'F'; cnt[k]+=1
          C='int g[4];\nint f(int c, int d, int i, int j, int* a) { int* p = &%s[i]; int* q = &%s[j]; %s return %s; }'%(A,A,' '.join(txt(z,A) for z in b),lv(r,A))
          cfd(OUT,'%s_%s_%d'%(k,nm,n),C,'int32 f(int32 c, int32 d, int32 i, int32 j, int32* a) { requires 0 <= i and i < 3; requires 0 <= j and j < 3; owns %s[0..4]; ensures result == old(%s); } by { %s%s%sclose(); }'%(A,spec(r,A),'step(); '*(6 if A=='g' else 4),''.join(map(prf,b)),'step(); '*ns(r)))
print(cnt)
