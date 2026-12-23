"""One loop over a malloc'd block, an alias to it and the caller's cell; passes free it and leave by undecided break/continue/
return/goto. Truth from an interpreter that tracks live blocks.  B2=OTHER J=3 OUT=DIR python3 heap_loops.py CLICK SEED COUNT"""
import random,subprocess,sys,os,concurrent.futures as F
from collections import Counter
B,SEED,N=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); R=random.Random(SEED); D=os.environ.get('OUT','w17')+f'/{SEED}'; os.makedirs(D,exist_ok=True)
class X(Exception):
    def __init__(s,k,v=None): s.k=k; s.v=v
W=lambda:R.choice(['p','p','q','m'])
def simple(): return R.choice([('w',W(),R.randint(2,4)),('w',W(),R.randint(2,4)),('rd',W()),('rd',W()),('set',R.choice(['p','q']),R.choice(['p','q','m'])),('sv',W(),R.randint(2,4))])
def ex(): return R.choice([('brk',),('brk',),('ret',R.randint(2,4)),('goto',),('cont',),('retr',)])
def iff():
    a=[simple() for _ in range(R.randint(0,1))]
    if R.random()<.6: a+=[('free',R.choice(['p','p','q']))]
    if R.random()<.3: a+=[simple()]
    if R.random()<.85: a+=[ex()]
    return('if',R.choice(['c','c','c == 0','i == 1','i == 2','*m == 1']),a or [simple()],None if R.random()<.7 else [simple()])
def gen():
    b=[simple() for _ in range(R.randint(0,2))]; b.insert(R.randrange(len(b)+1),iff())
    if R.random()<.3: b.append(iff())
    po=[R.choice([('rd','q'),('rd','p'),('rd','m'),('w','m',5),('free','p'),('if','c',[('free','p')],None)]) for _ in range(R.randint(0,2))]
    return b,po,R.randint(1,2)
def pr(b): return ' '.join(p1(s) for s in b)
def p1(s):
    o=s[0]
    if o=='w': return f'*{s[1]} = {s[2]};'
    if o=='sv': return f'setv({s[1]}, {s[2]});'
    if o=='rd': return f'r = *{s[1]};'
    if o=='set': return f'{s[1]} = {s[2]};' if s[1]!=s[2] else 'r = r;'
    if o=='free': return f'free({s[1]}); a = 0;'
    if o=='if': return f'if ({s[1]}) {{ {pr(s[2])} }}'+('' if s[3] is None else f' else {{ {pr(s[3])} }}')
    return {'ret':f'if (a) {{ free(h); }} return {s[1] if len(s)>1 else 0};','retr':'if (a) { free(h); } return r;','brk':'break;','cont':'continue;','goto':'goto out;'}[o]
def run(g,c):
    b,po,n=g; mem={'M':1,'H':1}; live={'M','H'}; v={'p':'H','q':'H','m':'M','r':1,'i':0,'c':c}; H=[]
    def at(z,frees=False):
        if v[z] not in live or frees and v[z]=='M': raise X('UB')
        return v[z]
    def st(bb):
        for t in bb:
            o=t[0]
            if o in('w','sv'): mem[at(t[1])]=t[2]
            elif o=='rd': v['r']=mem[at(t[1])]
            elif o=='set':
                v[t[1]]=v[t[2]]
            elif o=='free': live.discard(at(t[1],True))
            elif o=='if': st(t[2] if {'c':c!=0,'c == 0':c==0,'i == 1':v['i']==1,'i == 2':v['i']==2,'*m == 1':mem['M']==1}[t[1]] else t[3] or [])
            elif o=='ret': raise X('ret',t[1])
            elif o=='retr': raise X('ret',v['r'])
            else: raise X(o)
    def head(): H.append({'i':v['i'],'r':v['r'],'p':v['p'],'q':v['q'],'*M':mem['M'],'*H':mem['H'],'live':'H' in live})
    try:
        while 1:
            head()
            if not v['i']<n: break
            v['i']+=1
            try: st(b)
            except X as e:
                if e.k=='brk': break
                if e.k!='cont': raise
        st(po)
    except X as e:
        if e.k=='UB': return 'UB',H
        if e.k=='ret': return e.v,H
    return v['r'],H
def src(g):
    b,po,n=g; t=pr(b); return f'int r = 1; int i = 0; int *p = malloc(4); if (p == 0) {{ return 9; }} *p = 1; int *q = p; int *h = p; int a = 1; while (i < {n}) {{ i = i + 1; {t} }} {pr(po)} {"out: " if "goto out" in t else ""}if (a) {{ free(h); }} return r;'
def inv(H):
    out=[]; hs=[h for h in H if h['live']]
    for z,s in (('r','r'),('*M','*m')):
        w=sorted({h[z] for h in H}); 
        if len(w)==1: out.append(f'invariant {s} == {w[0]};')
        else: out+=[f'invariant i == {k} implies {s} == {u.pop()};' for k in sorted({h['i'] for h in H}) for u in [{h[z] for h in H if h['i']==k}] if len(u)==1]
    w={h['p'] for h in H}; u={h['q'] for h in H}
    own='owns m[0..1]; '; out+=['invariant a == 1;'] if len(hs)==len(H) else ['invariant a == 0;'] if not hs else []
    if w=={'H'} and len(hs)==len(H):
        own+='owns p[0..1]; owns allocation(p, 4); '; out.append('invariant h == p;'); x=sorted({h['*H'] for h in H}); out.append(f'invariant *p == {x[0]};' if len(x)==1 else f'invariant {" or ".join(f"*p == {y}" for y in x)};')
        if u=={'H'}: out.append('invariant q == p;')
    elif u=={'H'} and len(hs)==len(H):
        own+='owns q[0..1]; owns allocation(q, 4); '; out.append('invariant h == q;'); x=sorted({h['*H'] for h in H}); out.append(f'invariant {" or ".join(f"*q == {y}" for y in x)};')
        if w=={'M'}: out.append('invariant p == m;')
    if u=={'M'}: out.append('invariant q == m;')
    return own+' '.join(out)
seen=set(); runs=[]; k=0
while k<N:
    g=gen(); s=src(g)
    if s in seen: continue
    a={c:run(g,c) for c in(0,1)}
    if all(z[0]!='UB' for z in a.values()) and R.random()<.5: continue
    seen.add(s); k+=1; n=g[2]
    for nm,rq,vs in (('c0','c == 0',[a[0]]),('c1','c == 1',[a[1]]),('cc','0 <= c and c <= 1',[a[0],a[1]])):
        I=inv([h for z in vs for h in z[1]]); res={z[0] for z in vs}
        for v in range(1,6):
            tru=res=={v}
            if nm=='cc' and not tru and 'UB' not in res and v not in res: continue
            q=f'{D}/{k}.{nm}.{v}.t.md'
            open(q,'w').write(f'# t\n```c filename=g.c\n#include <stdlib.h>\nstatic void setv(int *p, int v) {{ *p = v; }}\nint f(int *m, int c) {{ {s} }}\n```\n```click\nverifying "g.c";\nint32 f(int32* m, int32 c) {{ owns m[0..1]; requires *m == 1; requires {rq}; ensures result == {v} or result == 9; }} by {{ PRE branch {{ true => {{ step(); close(); }} false => {{ }} }} step_until(loop(0).entry); loop {{ {I} invariant 0 <= i and i <= {n}; decreases {n} - i; }} step_until(function.exit); close(); }}\n```\n'.replace('PRE','step(); '*6))
            runs.append((q,tru,'UB' in res))
def go(r):
    try: q=subprocess.run([B,'verify',r[0]],capture_output=True,text=True,timeout=60)
    except subprocess.TimeoutExpired: return r,'TO',''
    return r,q.returncode,' '.join((q.stdout+q.stderr).split('\n')[1:5])[:260]
c=Counter()
with F.ThreadPoolExecutor(int(os.environ.get('J','2'))) as ex,open(f'{D}.res','w') as o:
    for (p,tru,ub),rc,m in ex.map(go,runs):
        t='T' if tru else 'UB' if ub else 'F'; c[(rc,t)]+=1; print(rc,t,p,m,sep='\t',file=o,flush=True)
        if rc==0 and not tru:
            B2=os.environ.get('B2'); print('BAD',t,p,'second build:',subprocess.run([B2,'verify',p],capture_output=True).returncode if B2 else '-',flush=True)
        elif not tru: os.remove(p)
print(N,len(runs),sorted(c.items(),key=str),flush=True)
