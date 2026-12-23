"""Two nested loops, both proved with `loop`; undecided break/continue/return/goto in either; x is written directly, by an
inlined callee or through a pointer. Truth from an interpreter.  B2=OTHER J=3 OUT=DIR python3 nested_proved_loops.py CLICK SEED COUNT"""
import random,subprocess,sys,os,concurrent.futures as F
from collections import Counter
B,SEED,N=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); R=random.Random(SEED); D=os.environ.get('OUT','w15')+f'/{SEED}'; os.makedirs(D,exist_ok=True)
class X(Exception):
    def __init__(s,k,v=None): s.k=k; s.v=v
def cond(l): return R.choice(['p','q','p == 0','q == 0','p == q']+(['j == 1','j == 2'] if l==2 else [])+['i == 1','i == 2'])
def asg(): return('set',R.choice(['r','x','x','y']),R.randint(1,3),R.choice(['=','=','c','p']))
def simple(l): return R.choice([('brk',),('brk',),('cont',),('ret',R.randint(1,3)),asg(),asg(),('goto',)])
def iff(l,d=0):
    a=[asg()] if R.random()<.3 else []
    a.append(simple(l) if d or R.random()<.8 else iff(l,1))
    return('if',cond(l),a,None if R.random()<.6 else [simple(l)])
def body(l): return [asg()]*(R.random()<.3)+[iff(l)]+([asg()] if R.random()<.5 else [])+([iff(l)] if R.random()<.25 else [])
def gen(): return body(1) if R.random()<.5 else [asg()]*(R.random()<.4),body(2),body(1) if R.random()<.4 else [asg()]*(R.random()<.5),R.randint(1,2),R.randint(1,2),R.choice(['x','x','r','y'])
def pr(b): return ' '.join(p1(s) for s in b)
def p1(s):
    if s[0]=='set': return {'=':f'{s[1]} = {s[2]};','c':f'setv(&{s[1]}, {s[2]});','p':f'*p{s[1]} = {s[2]};' if s[1]=='x' else f'{s[1]} = {s[2]};'}[s[3]]
    if s[0]=='if': return f'if ({s[1]}) {{ {pr(s[2])} }}'+('' if s[3] is None else f' else {{ {pr(s[3])} }}')
    return {'ret':f'return {s[1] if len(s)>1 else 0};','brk':'break;','cont':'continue;','goto':'goto out;'}[s[0]]
def run(g,p,q):
    v={'p':p,'q':q,'r':1,'x':1,'y':1,'i':0,'j':0}; H0=[];H1=[]
    snap=lambda:dict(v)
    def st(b):
        for t in b:
            if t[0]=='set': v[t[1]]=t[2]
            elif t[0]=='if': st(t[2] if eval(t[1],{},v) else t[3] or [])
            else: raise X(t[0],t[1] if len(t)>1 else None)
    a,b,c,n,m,ret=g
    try:
        while 1:
            H0.append(snap())
            if not v['i']<n: break
            v['i']+=1
            try:
                st(a); v['j']=0
                while 1:
                    H1.append(snap())
                    if not v['j']<m: break
                    v['j']+=1
                    try: st(b)
                    except X as e:
                        if e.k=='brk': break
                        if e.k!='cont': raise
                st(c)
            except X as e:
                if e.k=='brk': break
                if e.k!='cont': raise
    except X as e:
        if e.k=='ret': return e.v,H0,H1
    return v[ret],H0,H1
def src(g):
    a,b,c,n,m,ret=g; t=pr(a)+pr(b)+pr(c)
    return f'int r = 1; int x = 1; int y = 1; int *px = &x; int i = 0; int j = 0; while (i < {n}) {{ i = i + 1; {pr(a)} j = 0; while (j < {m}) {{ j = j + 1; {pr(b)} }} {pr(c)} }} {"out: " if "goto out" in t else ""}return {ret};'
def inv(H,ks,extra=()):
    out=[]
    for z in ('r','x','y'):
        w=sorted({h[z] for h in H})
        if len(w)==1: out.append(f'invariant {z} == {w[0]};')
        else:
            out.append(f'invariant {" or ".join(f"{z} == {u}" for u in w)};')
            for k in ks:
                for kv in sorted({h[k] for h in H}):
                    u={h[z] for h in H if h[k]==kv}
                    if len(u)==1: out.append(f'invariant {k} == {kv} implies {z} == {u.pop()};')
    return ' '.join(out)
seen=set(); runs=[]; k=0
while k<N:
    g=gen(); s=src(g)
    if s in seen: continue
    seen.add(s); k+=1; a={(p,q):run(g,p,q) for p in(0,1) for q in(0,1)}; n,m=g[3],g[4]
    for (P,Q) in R.sample([(0,0),(0,1),(1,0),(1,1)],2):
        res,H0,H1=a[(P,Q)]
        i0=f'invariant px == &x; invariant 0 <= i and i <= {n}; decreases {n} - i;'
        i1=f'invariant px == &x; invariant 1 <= i and i <= {n}; invariant 0 <= j and j <= {m}; decreases {m} - j;'
        I0,I1=inv(H0,['i']),inv(H1,['i','j']) if H1 else ''
        st0,st1='invariant r == 1; invariant x == 1; invariant y == 1;','invariant r == 1; invariant x == 1; invariant y == 1;'
        for v in range(1,4):
            for sn,(u,w) in {'t':(I0,I1),'s':(st0,st1),'m':(I0,st1),'k':(st0,I1)}.items():
                if v==res and sn!='t': continue
                q=f'{D}/{k}.{P}{Q}.{v}.{sn}.md'; tail='' if R.random()<.5 else 'step_until(loop(0).back_edge); '
                open(q,'w').write(f'# t\n```c filename=g.c\nstatic void setv(int *p, int v) {{ *p = v; }}\nint f(int p, int q) {{ {s} }}\n```\n```click\nverifying "g.c";\nint32 f(int32 p, int32 q) {{ requires p == {P} and q == {Q}; ensures result == {v}; }} by {{ step_until(loop(0).entry); loop {{ {u} {i0} maintain by {{ step_until(loop(1).entry); loop {{ {w} {i1} }} {tail}}} }} step_until(function.exit); close(); }}\n```\n')
                runs.append((q,v==res,sn))
def go(r):
    try: q=subprocess.run([B,'verify',r[0]],capture_output=True,text=True,timeout=60)
    except subprocess.TimeoutExpired: return r,'TO',''
    return r,q.returncode,' '.join((q.stdout+q.stderr).split('\n')[1:5])[:260]
c=Counter()
with F.ThreadPoolExecutor(int(os.environ.get('J','2'))) as ex,open(f'{D}.res','w') as o:
    for (p,tru,sn),rc,m in ex.map(go,runs):
        c[(rc,'T' if tru else 'F')]+=1; print(rc,'T' if tru else 'F',p,m,sep='\t',file=o,flush=True)
        if rc==0 and not tru:
            B2=os.environ.get('B2'); print('BAD',p,'second build:',subprocess.run([B2,'verify',p],capture_output=True).returncode if B2 else '-',flush=True)
        elif not tru: os.remove(p)
print(N,len(runs),sorted(c.items(),key=str),flush=True)
