"""Outer loop proved with `loop`, an inner loop or switch stepped through, undecided break/continue/return in its arms.
Truth comes from a small interpreter; nothing is compiled.   B2=OTHER J=3 OUT=DIR python3 fz11.py CLICK SEED COUNT"""
import random,subprocess,sys,os,itertools,concurrent.futures as F
from collections import Counter
B,SEED,N=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); R=random.Random(SEED); D=os.environ.get('OUT','w16')+f'/{SEED}'; os.makedirs(D,exist_ok=True)
class Ret(Exception): pass
class Brk(Exception): pass
class Cont(Exception): pass
class Long(Exception): pass
C=['p','p','q','p == 0','q == 0']
def simple(j=1): return R.choice([('brk',),('brk',),('cont',),('ret',R.randint(1,3)),('asg','r',R.randint(1,3))]) if j else ('asg','r',R.randint(1,3))
def iff(d=0):
    a=[simple()] if d or R.random()<.8 else [iff(1)]
    if a[0][0]=='asg' and R.random()<.5: a.append(simple())
    return('if',R.choice(C),a,None if R.random()<.6 else [simple()])
def inner():
    b=[iff()]
    if R.random()<.3: b.insert(0,('asg','r',R.randint(1,3)))
    if R.random()<.3: b.append(iff(1))
    b.append(R.choice([('brk',),('ret',R.randint(1,3)),('brk',)]))
    o=R.choice(['w','w','w','sw','sw','do','no','wsw'])
    if o=='w': return('while1',b)
    if o=='do': return('do0',b)
    if o=='no': return b[0]
    if o=='wsw': return('while1',[('sw',b,[simple()]),('brk',)])
    return('sw',b,[simple()]) if R.random()<.6 else ('sw',[simple()],b)
def gen():
    kind='for'
    U=R.randint(4,6); globals().__setitem__('UPD',U)
    return kind+str(U),[inner()]+([('asg','r',R.randint(1,3))] if R.random()<.4 else [])+([iff(1)] if R.random()<.2 else [])+([('ret',R.randint(1,3))] if R.random()<.5 else [('brk',)] if kind=='one' or R.random()<.4 else []),R.choice(['0','r'])
def pr(b): return ' '.join(p1(s) for s in b)
def p1(s):
    o=s[0]
    if o=='asg': return f'{s[1]} = {s[2]};'
    if o=='inc': return 'i = i + 1;'
    if o=='if': return f'if ({s[1]}) {{ {pr(s[2])} }}'+('' if s[3] is None else f' else {{ {pr(s[3])} }}')
    if o=='while1': return f'while (1) {{ {pr(s[1])} }}'
    if o=='do0': return f'do {{ {pr(s[1])} }} while (0);'
    if o=='sw': return f'switch (q) {{ case 0: {pr(s[1])} {"" if s[1][-1][0] in ("brk","ret","cont") else "break;"} default: {pr(s[2])} }}'
    return {'ret':f'return {s[1]};' if o=='ret' else '','brk':'break;','cont':'continue;'}[o]
class M:
    def __init__(s,p,q): s.v={'p':p,'q':q,'r':1,'i':0}; s.k=0; s.heads=[]
    def blk(s,b):
        for t in b: s.st(t)
    def st(s,t):
        s.k+=1
        if s.k>300: raise Long()
        o=t[0]
        if o=='asg': s.v[t[1]]=t[2]
        elif o=='inc': s.v['i']+=1
        elif o=='ret': raise Ret(t[1])
        elif o=='brk': raise Brk()
        elif o=='cont': raise Cont()
        elif o=='if': s.blk(t[2] if eval(t[1],{},s.v) else t[3] or [])
        elif o=='while1':
            while 1:
                s.k+=1
                if s.k>300: raise Long()
                try: s.blk(t[1])
                except Cont: continue
                except Brk: break
        elif o=='do0':
            try: s.blk(t[1])
            except (Cont,Brk): pass
        elif o=='sw':
            try: s.blk(t[1] if s.v['q']==0 else t[2])
            except Brk: pass
def run(g,p,q):
    kind,b,ret=g; m=M(p,q)
    try:
        while kind=='one' or m.v['i']<2:
            m.heads.append((m.v['i'],m.v['r'])); m.k+=1
            if m.k>300: raise Long()
            if kind=='cnt': m.st(('inc',))
            try: m.blk(b)
            except Cont: pass
            except Brk: break
            if kind[0]=='f': m.v['i']+=1; m.v['r']=int(kind[3:])
        else: m.heads.append((m.v['i'],m.v['r']))
        return (0 if ret=='0' else m.v['r']),m
    except Ret as e: return e.args[0],m
    except Long: return None,m
def src(g):
    kind,b,ret=g
    if kind[0]=='f': return f'int r = 1; int i = 0; for (; i < 2; i = i + 1, r = {kind[3:]}) {{ {pr(b)} }} return {ret};'
    return f'int r = 1; int i = 0; while ({"1" if kind=="one" else "i < 2"}) {{ {"i = i + 1; " if kind=="cnt" else ""}{pr(b)} }} return {ret};'
FIN='finish(); step_until(function.exit); close();'
def arm(b):
    s=scr(b); z=R.random()
    if z<.35: return s
    if z<.65: return FIN
    if z<.8: return s+' '+FIN
    return s+' step_until(function.exit); close();'
def scr(b):
    out=[]
    for t in b or []:
        if t[0]=='if': out.append(f'branch {{ true => {{ {arm(t[2])} }} false => {{ {arm(t[3])} }} }}')
        elif t[0] in('while1','do0'): out+=['step();',scr(t[1])]
        elif t[0]=='sw': out+=['step();'] ; break
        else: out.append('step();')
        if t[0] in('brk','ret','cont'): break
    return ' '.join(out)

class Big(Exception): pass
def tree(g,mut):
    """A decision tree over the undecided conditions, by replaying the body for every (p,q) still possible."""
    def path(p,q):
        ev=[]; m=M(p,q); m.v['i']=1 if g[0]=='cnt' else 0
        def st(t):
            m.k+=1
            if m.k>60: raise Big()
            o=t[0]
            if o=='if':
                ev.append(('c',t[1],bool(eval(t[1],{},m.v)),t)); [st(u) for u in (t[2] if ev[-1][2] else t[3] or [])]
            elif o=='while1':
                while 1:
                    ev.append(('s',))
                    try: [st(u) for u in t[1]]
                    except Cont: continue
                    except Brk: break
            elif o=='do0':
                try: [st(u) for u in t[1]]
                except (Cont,Brk): pass
                ev.append(('s',))
            elif o=='sw':
                ev.append(('w','q == 0',m.v['q']==0,t))
                try: [st(u) for u in (t[1] if m.v['q']==0 else t[2])]
                except Brk: pass
            else:
                ev.append(('s',))
                if o=='ret': ev.append(('r',)); raise Ret(0)
                if o=='brk': raise Brk()
                if o=='cont': raise Cont()
        try: [st(t) for t in g[1]]
        except (Ret,Cont): pass
        except Brk: ev.append(('b',))
        return ev
    P={(p,q):path(p,q) for p in(0,1) for q in(0,1)}
    def go(S,n):
        out=[]
        while 1:
            evs=[P[z][n] if n<len(P[z]) else ('end',) for z in S]; e=evs[0]
            if e[0]=='end': return out
            if e[0]=='s': out.append('step();'); n+=1
            elif e[0]=='r': return out+(['close();'] if mut<2 or R.random()<.5 else [])
            elif e[0]=='b': return out+(['step_until(function.exit); close();'] if mut==1 or mut>1 and R.random()<.3 else [])
            else:
                a=[z for z,x in zip(S,evs) if x[2]]; b=[z for z,x in zip(S,evs) if not x[2]]
                if not a or not b: out.append('step();'); n+=1; continue
                ta,tb=go(a,n+1),go(b,n+1)
                if e[0]=='w': return out+[f'if q == 0 {{ step(); {" ".join(ta)} }} else {{ step(); {" ".join(tb)} }}']
                def w(t,z):
                    f='finish(); ' if mut==0 or mut==1 or R.random()<.6 else ''
                    if mut>1 and t and R.random()<.4: j=R.randrange(len(t)+1); t=t[:j]+[f.strip()]+t[j:]; f=''
                    if mut>2 and t and R.random()<.4: t=t[:R.randrange(len(t))]
                    return f+' '.join(t)
                return out+[f'branch {{ true => {{ {w(ta,a)} }} false => {{ {w(tb,b)} }} }}']
    return ' '.join(go(list(P),0))
seen=set(); runs=[]; k=0
while k<N:
    g=gen(); s=src(g)
    if s in seen: continue
    a={(p,q):run(g,p,q) for p in(0,1) for q in(0,1)}
    if any(z[0] is None for z in a.values()): continue
    seen.add(s); k+=1
    H=[h for z in a.values() for h in z[1].heads]; rs={h[1] for h in H}
    iv=(f'invariant r == {rs.pop()}; ' if len(rs)==1 else ' '.join(f'invariant i == {z} implies r == {u};' for z,u in sorted({(h[0],h[1]) for h in H if len({t[1] for t in H if t[0]==h[0]})==1})))+('invariant 0 <= i and i <= 2; decreases 2 - i;' if g[0][0]=='f' else 'decreases 1;')
    wide=(f'invariant 0 <= r and r <= 6; ' if len(rs)>1 else '')
    pre='step(); ' if g[0]=='cnt' else ''
    S={'auto':f'loop {{ {wide}{iv} }}'}
    for j in range(9):
        try: S[f's{j}']=f'loop {{ {wide}{iv} maintain by {{ {pre}{tree(g,min(j,3))} }} }}'
        except Big: pass
    S={x:y for y,x in {v:u for u,v in S.items()}.items()}
    for nm,rq,sel in (('p1','p == 1',lambda p,q:p==1),('p0','p == 0',lambda p,q:p==0)):
        vs=[z[0] for (p,q),z in a.items() if sel(p,q)]
        for v in range(7):
            tru=all(z==v for z in vs)
            for sn,sc in S.items():
                q=f'{D}/{k}.{nm}.{v}.{sn}.md'
                open(q,'w').write(f'# t\n```c filename=g.c\nint f(int p, int q) {{ {s} }}\n```\n```click\nverifying "g.c";\nint32 f(int32 p, int32 q) {{ requires 0 <= p and p <= 1 and 0 <= q and q <= 1; ensures {rq} implies result == {v}; }} by {{ step_until(loop(0).entry); {sc} step_until(function.exit); close(); }}\n```\n')
                runs.append((q,tru,sn=='auto'))
def go(r):
    try: q=subprocess.run([B,'verify',r[0]],capture_output=True,text=True,timeout=60)
    except subprocess.TimeoutExpired: return r,'TO',''
    return r,q.returncode,' '.join((q.stdout+q.stderr).split('\n')[1:5])[:260]
c=Counter()
with F.ThreadPoolExecutor(int(os.environ.get('J','2'))) as ex,open(f'{D}.res','w') as o:
    for (p,tru,au),rc,m in ex.map(go,runs):
        c[(rc,'T' if tru else 'F','auto' if au else 'script')]+=1; print(rc,'T' if tru else 'F',p,m,sep='\t',file=o,flush=True)
        if rc==0 and not tru:
            B2=os.environ.get('B2'); print('BAD',p,'second build:',subprocess.run([B2,'verify',p],capture_output=True).returncode if B2 else '-',flush=True)
        elif not tru: os.remove(p)
print(N,len(runs),sorted(c.items(),key=str),flush=True)
