"""Random programs whose block-scoped locals end in every way C allows, with a pointer kept past the scope.
The truth comes from a small interpreter that tracks object lifetimes: a program that reads or writes a dead
object must verify for NO claim. Nothing is compiled.
    B2=OTHER J=4 OUT=DIR LOOPS=0|1 python3 fz9.py CLICK SEED COUNT"""
import random,subprocess,sys,os,concurrent.futures as F
from collections import Counter
B,SEED,N=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); R=random.Random(SEED); D=os.environ.get('OUT','w14')+f'/{SEED}'; os.makedirs(D,exist_ok=True)
LOOPS=int(os.environ.get('LOOPS','0'))
class UB(Exception): pass
class Ret(Exception): pass
class Brk(Exception): pass
class Cont(Exception): pass
class Goto(Exception): pass
V=lambda:R.choice([7,7,7,9])
COND=['1','n','n == 0','n == 1','0']
# statements are tuples; vis = names visible (for choosing), ctx = 'loop'/'sw'/None
def block(d,vis,ctx,first=None):
    vis=set(vis); out=[]
    for _ in range(R.randint(1,3)):
        s=stmt(d,vis,ctx); out.append(s)
        if s[0]=='decl': vis.add(s[1])
        if s[0] in('ret','brk','cont','goto'): break
    return out
def stmt(d,vis,ctx):
    free=[z for z in 'abcd' if z not in vis]
    o=R.choices(['decl','ptr','pw','pr','asg','if','block','do0','sw','ret','jump','goto','set','loop'],[5,5,2,2,1,6 if d<3 else 0,2 if d<3 else 0,0,1.5 if d<2 else 0,1.5 if d else 0,2 if ctx else 0,.7 if d else 0,2,0])[0]
    if o=='decl':
        if free: return('decl',R.choice(free),V())
        o='asg'
    if o=='ptr':
        inner=[z for z in vis if z in 'abcd']; return('ptr',R.choice(inner*3+['x']))
    if o=='pw': return('pw',V())
    if o=='pr': return('pr',)
    if o=='asg': return('asg',R.choice(sorted(vis)),V())
    if o=='set': return('set',R.choice(sorted(vis)),V())
    if o=='if':
        c=R.choice(COND); a=block(d+1,vis,ctx)
        if R.random()<.4 and a[-1][0] not in('ret','brk','cont','goto'): a.append(('if',R.choice(['n','n == 0','n == 1']),[R.choice([('ret',V()),('goto',),('ret',V())])],None))
        return('if',c,a,block(d+1,vis,ctx) if R.random()<.35 else ([] if R.random()<.1 else None))
    if o=='block': return('block',block(d+1,vis,ctx))
    if o=='sw': return('sw',block(d+1,vis,'sw'),block(d+1,vis,'sw'))
    if o=='ret': return('ret',V())
    if o=='jump': return('brk',) if ctx=='sw' or R.random()<.5 else ('cont',)
    if o=='goto': return('goto',)
K7=('ret',7)
def T():
    c=lambda:R.choice(['n','n == 0','n == 1'])
    z=R.choice([K7,K7,('goto',)])
    return R.choice([[],[('if',c(),[z],None)],[('if',c(),[z],None)],[('if',c(),[z],[])],[('if',c(),[],[z])],[('if',c(),[('if',c(),[z],None)],None)],
      [('if',c(),[z],[('asg','r',2)])],[('sw',[z],[])],[('sw',[],[z])],[('block',[('if',c(),[z],None)])],[('if',c(),[z],None),('asg','r',2)],
      [('if',c(),[('decl','b',7),z],None)],[('if',c(),[z],None),('if',c(),[K7],None)],[('if',c(),[('asg','r',2)],None)],[('if',c(),[('ptr','x')],[K7])],[('if',c(),[K7],[K7])]])
def outer(B,d=0):
    c=R.choice(['1','1','n','n == 0','n == 1']); E=R.choice([[],[('asg','r',3)],[('asg','x',7)],[K7],[('decl','c',7),('ptr','c')]])
    s=R.choice([('if',c,B,None),('if',c,B,None),('if',c,B,E),('if',c,E,B),('block',B),('sw',B,E),('sw',E,B)])
    if d<2 and R.random()<.45: return outer(([('decl','d',7)] if R.random()<.4 else [])+[s]+T()*(R.random()<.4),d+1)
    return s
def gen():
    B=[('decl','a',7),('ptr','a')]+R.choice([[],[],[('asg','r',2)],[('set','a',7)]])+T()
    out=[outer(B)]+R.choice([[],[],T()])
    lp=None
    if LOOPS: lp=(R.choice([1,1,2]),([('ptr','x')]*(R.random()<.3))+out+R.choice([[],[('if','n',[R.choice([('brk',),('cont',),K7])],None)]])); out=[]
    post=[('if','1',[('decl','q0',1),('set','q0',9)],None)] if R.random()<.5 else []
    return out,lp,post,'*p'
def pr(b): return ' '.join(p1(s) for s in b)
def p1(s):
    o=s[0]
    if o=='decl': return f'int {s[1]} = {s[2]};' if s[1]!='x' else ''
    if o=='ptr': return f'p = &{s[1]};'
    if o=='pw': return f'*p = {s[1]};'
    if o=='pr': return 'r = *p;'
    if o=='asg': return f'{s[1]} = {s[2]};'
    if o=='set': return f'set(&{s[1]}, {s[2]});'
    if o=='if': return f'if ({s[1]}) {{ {pr(s[2])} }}'+('' if s[3] is None else f' else {{ {pr(s[3])} }}')
    if o=='block': return f'{{ {pr(s[1])} }}'
    if o=='sw': return f'switch (n) {{ case 0: {{ {pr(s[1])} break; }} default: {{ {pr(s[2])} }} }}'
    if o=='ret': return f'return {s[1]};'
    return {'brk':'break;','cont':'continue;','goto':'goto out;'}[o]
class M:
    def __init__(s,n): s.n=n; s.mem=[]; s.env={}; s.p=None; s.r=1; s.heads=[]
    def new(s,z,v): s.mem.append([v,True]); s.env[z]=len(s.mem)-1
    def d(s):
        if not s.mem[s.p][1]: raise UB()
        return s.mem[s.p]
    def blk(s,b):
        e=dict(s.env); k=[]
        try:
            for t in b:
                s.st(t)
                if t[0]=='decl': k.append(s.env[t[1]])
        finally:
            for z in k: s.mem[z][1]=False
            s.env=e
    def asg(s,t):
        if t[1]=='r': s.r=t[2]
        else: s.mem[s.env[t[1]]][0]=t[2]
    def st(s,t):
        o=t[0]
        if o=='decl': s.new(t[1],t[2])
        elif o=='ptr': s.p=s.env[t[1]]
        elif o=='pw': s.d()[0]=t[1]
        elif o=='pr': s.r=s.d()[0]
        elif o in('asg','set'): s.asg(t)
        elif o=='if': s.blk(t[2] if {'1':True,'0':False,'n':s.n!=0,'n == 0':s.n==0,'n == 1':s.n==1}[t[1]] else (t[3] or []))
        elif o=='block': s.blk(t[1])
        elif o=='sw':
            try: s.blk(t[1] if s.n==0 else t[2])
            except Brk: pass
        elif o=='ret': raise Ret(t[1])
        elif o=='brk': raise Brk()
        elif o=='cont': raise Cont()
        elif o=='goto': raise Goto()
def run(g,n):
    pre,lp,post,ret=g; m=M(n); m.new('x',1); m.p=0
    try:
        try:
            for t in pre: m.st(t)
            if lp:
                for i in range(lp[0]):
                    m.heads.append((i,m.mem[0][0],m.r,m.p))
                    try: m.blk(lp[1])
                    except Cont: pass
                    except Brk: break
                else: m.heads.append((lp[0],m.mem[0][0],m.r,m.p))
            for t in post: m.st(t)
        except Goto: pass
        return (m.d()[0] if ret=='*p' else m.r if ret=='r' else m.mem[0][0]),m
    except UB: return 'UB',m
    except Ret as e: return e.args[0],m
def src(g):
    pre,lp,post,ret=g; b=pr(pre)
    if lp: b+=f' int i = 0; for (; i < {lp[0]}; i++) {{ {pr(lp[1])} }}'
    b+=' '+pr(post); return f'int x = 1; int r = 1; int* p = &x; {b} {"out: " if "goto out" in b else ""}return {ret};'
seen=set(); runs=[]; k=0
while k<N:
    g=gen(); s=src(g)
    if s in seen: continue
    a=[run(g,0),run(g,1)]
    if not any(z[0]=='UB' for z in a) and R.random()<.8: continue
    seen.add(s); k+=1
    lits=sorted({int(z.strip(';,)')) for z in s.split() if z.strip(';,)').isdigit() and int(z.strip(';,)'))>0})
    for nm,rq,vs in (('n0','n == 0',a[:1]),('n1','n == 1',a[1:]),('nn','0 <= n and n <= 1',a)):
        for v in lits:
            tru=all(z[0]==v for z in vs)
            prf=''
            if g[1]:
                H=[h for z in vs for h in z[1].heads]; iv=['invariant p == &x;'] if all(h[3]==0 for h in H) else []
                for j,q in ((1,'x'),(2,'r')):
                    w={h[j] for h in H}
                    if len(w)==1: iv.append(f'invariant {q} == {w.pop()};')
                prf=f'by {{ step_until(loop(0).entry); loop {{ {" ".join(iv)} invariant 0 <= i and i <= {g[1][0]}; decreases {g[1][0]} - i; }} step_until(function.exit); close(); }}' if H else ''
            q=f'{D}/{k}.{nm}.{v}.md'
            open(q,'w').write(f'# t\n```c filename=g.c\nvoid set(int* q, int v) {{ *q = v; }}\nint f(int n) {{ {s} }}\n```\n```click\nverifying "g.c";\nvoid set(int32* q, int32 v) {{ owns *q; ensures *q == v; }}\nint32 f(int32 n) {{ requires {rq}; ensures result == {v}; }} {prf}\n```\n')
            runs.append((q,tru,any(z[0]=='UB' for z in vs)))
def go(r):
    try: q=subprocess.run([B,'verify',r[0]],capture_output=True,text=True,timeout=60)
    except subprocess.TimeoutExpired: return r,'TO',''
    return r,q.returncode,' '.join((q.stdout+q.stderr).split('\n')[1:5])[:230]
c=Counter()
with F.ThreadPoolExecutor(int(os.environ.get('J','2'))) as ex,open(f'{D}.res','w') as o:
    for (p,tru,ub),rc,m in ex.map(go,runs):
        c[(rc,'T' if tru else 'UB' if ub else 'F')]+=1; print(rc,'T' if tru else 'UB' if ub else 'F',p,m,sep='\t',file=o,flush=True)
        if rc==0 and not tru:
            B2=os.environ.get('B2'); print('BAD','UB' if ub else 'F',p,'second build:',subprocess.run([B2,'verify',p],capture_output=True).returncode if B2 else '-',flush=True)
        elif not tru: os.remove(p)
print(N,sorted(c.items(),key=str),flush=True)
