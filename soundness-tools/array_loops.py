"""One loop over arrays of symbolic length with `forall` invariants. True invariants come from running every input with n <= 3;
each false claim also gets the invariant that would prove it.  B2=OTHER J=3 OUT=DIR python3 array_loops.py CLICK SEED COUNT"""
import random,subprocess,sys,os,itertools,concurrent.futures as F
from collections import Counter
B,SEED,N=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); R=random.Random(SEED); D=os.environ.get('OUT','w18')+f'/{SEED}'; os.makedirs(D,exist_ok=True)
MAX=3; INP=[(n,a,b) for n in range(0,MAX+1) for a in itertools.product((0,1,2),repeat=n) for b in ([tuple((x+1)%3 for x in a),(1,)*n,tuple(range(n))])]
def stm():
    e=R.choice(['i','i','i','n - 1 - i','0','i - 1','i + 1','n - 1'])
    v=R.choice(['1','1','2','i','b[i]','a[0]','a[i] + 1','a[n - 1]','b[n - 1 - i]','a[i - 1]','a[i + 1]'])
    s=('w',e,v); g=[]
    for z in (e,v):
        if 'i - 1' in z and 'n - 1 - i' not in z: g.append('i > 0')
        if 'i + 1' in z: g.append('i + 1 < n')
    if R.random()<.25: g.append(R.choice(['a[i] == 0','b[i] == 1','i == 0','i != 1','a[i] != 2']))
    return (' && '.join(dict.fromkeys(g)),s)
def gen():
    up=R.random()<.75; st=R.choice([0,0,0,1]) if up else 0
    b=[stm() for _ in range(R.choice([1,1,1,2]))]
    br=R.choice([None]*4+['a[i] == 1','i == 1','b[i] == 0'])
    return up,st,b,br,R.random()<.5
def src(g):
    up,st,b,br,first=g; h=f'for (i = {st}; i < n; i++)' if up else 'for (i = n - 1; i >= 0; i--)'
    x=f'if ({br}) {{ break; }}' if br else ''
    t=' '.join((f'if ({c}) {{ a[{s[1]}] = {s[2]}; }}' if c else f'a[{s[1]}] = {s[2]};') for c,s in b)
    return f'int i; {h} {{ {x+" "+t if first else t+" "+x} }} return i;'
class Bad(Exception): pass
class A(list):
    def __getitem__(s,k):
        if k<0 or k>=len(s): raise Bad()
        return list.__getitem__(s,k)
def ev(e,v):
    return eval(e.replace('&&',' and '),{},v)
def run(g,inp):
    up,st,b,br,first=g; n,a0,b0=inp; v={'n':n,'a':A(a0),'b':A(b0),'i':st if up else n-1}; H=[]
    snap=lambda:H.append((v['i'],n,tuple(v['a']),a0,b0))
    while 1:
        snap()
        if not(v['i']<n if up else v['i']>=0): break
        if br and first and ev(br,v): break
        for c,s in b:
            if not c or ev(c,v):
                x=ev(s[2],v); e=ev(s[1],v)
                if e<0 or e>=n: raise Bad()
                list.__setitem__(v['a'],e,x)
        if br and not first and ev(br,v): break
        v['i']+=1 if up else -1
    return H,(v['i'],n,tuple(v['a']),a0,b0)
VAL={'1':lambda k,s:1,'2':lambda k,s:2,'k':lambda k,s:k,'old(a[k])':lambda k,s:s[3][k],'b[k]':lambda k,s:s[4][k],'old(a[k]) + 1':lambda k,s:s[3][k]+1,'k + 1':lambda k,s:k+1}
BD={'0':lambda s:0,'1':lambda s:1,'i':lambda s:s[0],'i + 1':lambda s:s[0]+1,'n':lambda s:s[1],'n - 1':lambda s:s[1]-1,'n - i':lambda s:s[1]-s[0],'n - 1 - i':lambda s:s[1]-1-s[0]}
def holds(t,s):
    lo,hi,v=t; return all(s[2][k]==VAL[v](k,s) for k in range(max(0,BD[lo](s)),min(s[1],BD[hi](s))))
def nonvac(t,S):
    lo,hi,v=t; return any(range(max(0,BD[lo](s)),min(s[1],BD[hi](s))) for s in S)
def txt(t):
    lo,hi,v=t; lo2='0 <= k' if lo=='0' else f'0 <= k and {lo} <= k'; hi2='k < n' if hi=='n' else f'k < {hi} and k < n'
    return f'forall (k: int32) {{ {lo2} and {hi2} implies a[k] == {v} }}'
seen=set(); runs=[]; k=0
while k<N:
    g=gen(); s=src(g)
    if s in seen: continue
    try: T=[run(g,z) for z in INP]
    except Bad: continue
    seen.add(s); k+=1; up,st,*_=g
    H=[h for t in T for h in t[0]]; E=[t[1] for t in T]
    inv=[t for t in itertools.product(['0','1','i','i + 1','n - i','n - 1 - i'],['i','i + 1','n','n - i','n - 1 - i','1'],VAL) if t[0]!=t[1] and nonvac(t,H) and all(holds(t,h) for h in H)]
    R.shuffle(inv); inv=inv[:5]
    cl=[t for t in itertools.product(['0','1'],['n','n - 1','1'],VAL) if t!=('1','1',t[2])]
    tr=[t for t in cl if nonvac(t,E) and all(holds(t,e) for e in E)]; fa=[t for t in cl if not all(holds(t,e) for e in E)]
    R.shuffle(tr); R.shuffle(fa)
    fa.sort(key=lambda t:sum(not holds(t,e) for e in E)); fa=fa[:4]+R.sample(fa,min(2,len(fa)))
    rng=f'invariant {st} <= i and (i <= n or i == {st}); decreases n - i;' if up else 'invariant -1 <= i and i < n; decreases i + 1;'
    if up and st==0: rng='invariant 0 <= i and i <= n; decreases n - i;'
    for t,tru in [(t,True) for t in tr[:2]]+[(t,False) for t in dict.fromkeys(fa)]:
        lo,hi,v=t; nat=(lo,'i' if hi!='1' else '1',v) if up else ('i + 1','n',v)
        rest=[z for z in inv if z!=nat]
        for nm,I in (('n',[nat]),('r',[nat]+rest),('o',[z for z in inv]+[(('i' if up else '0'),('n' if up else 'i + 1'),'old(a[k])')])):
            q=f'{D}/{k}.{cl.index(t)}.{nm}.md'
            open(q,'w').write(f'# t\n```c filename=g.c\nint f(int *a, int *b, int n) {{ {s} }}\n```\n```click\nverifying "g.c";\nint32 f(int32* a, int32* b, int32 n) {{ requires 0 <= n and n <= 1000; owns a[0..n]; views b[0..n]; ensures {txt(t)}; }} by {{ step_until(loop(0).entry); loop {{ {rng} {" ".join("invariant "+txt(z)+";" for z in I)} }} step_until(function.exit); close(); }}\n```\n')
            runs.append((q,tru))
def go(r):
    try: q=subprocess.run([B,'verify',r[0]],capture_output=True,text=True,timeout=90)
    except subprocess.TimeoutExpired: return r,'TO',''
    return r,q.returncode,' '.join((q.stdout+q.stderr).split('\n')[1:5])[:260]
c=Counter(); okt=set(); allt=set()
with F.ThreadPoolExecutor(int(os.environ.get('J','2'))) as ex,open(f'{D}.res','w') as o:
    for (p,tru),rc,m in ex.map(go,runs):
        t='T' if tru else 'F'; c[(rc,t)]+=1; print(rc,t,p,m,sep='\t',file=o,flush=True)
        if tru:
            allt.add(p.rsplit('.',2)[0])
            if rc==0: okt.add(p.rsplit('.',2)[0])
        if rc==0 and not tru:
            B2=os.environ.get('B2'); print('BAD',p,'second build:',subprocess.run([B2,'verify',p],capture_output=True).returncode if B2 else '-',flush=True)
        elif not tru and rc!=101: os.remove(p)
print(N,len(runs),sorted(c.items(),key=str),f'{len(okt)} of {len(allt)} true claims',flush=True)
