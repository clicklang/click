# Loop fuzzer: random loops with random written invariants, measures and claims; judged by running them. CLICK SEED SECONDS
import random,subprocess,sys,time,os,collections,re
CL,SEED,SECS=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); R=random.Random(SEED); D=f'lrun{SEED}'; os.makedirs(D,exist_ok=True)
NEST=float(os.environ.get('NEST','.3'))
class UB(Exception): pass
class Brk(Exception): pass
class Cont(Exception): pass
class Div(Exception): pass
class Und(Exception): pass
class Arr:
    def __init__(s,v,ex=UB): s.v=list(v); s.ex=ex
    def __getitem__(s,i):
        if not 0<=i<len(s.v): raise s.ex()
        return s.v[i]
    def __setitem__(s,i,x):
        if not 0<=i<len(s.v): raise s.ex()
        s.v[i]=x
def chk(v):
    if not -2**31<=v<2**31: raise UB()
    return v
HOLD=float(os.environ.get('HOLD','0'))
CALLS=float(os.environ.get('CALLS','0'))
# name: (C prototype, contract, argument kinds, effect)
def w(p,t,v): p[t]=v
rnd=lambda:R.choice([0,1,-1,2,3,5,-7,100])
X={
'a':('void a(int *p);','extern void a(int *p) { owns *p; requires *p < 1000000; ensures *p == old(*p) + 1; }',lambda g,s:s(g()+1 if g()<1000000 else ub())),
'any':('void any(int *p);','extern void any(int *p) { owns *p; }',lambda g,s:s(rnd())),
'z':('void z(int *p);','extern void z(int *p) { owns *p; ensures *p == 0 or *p == old(*p); }',lambda g,s:s(R.choice([0,g()]))),
'pos':('void pos(int *p);','extern void pos(int *p) { owns *p; ensures 0 <= *p and *p <= 3; }',lambda g,s:s(R.randint(0,3))),
'iset':('static void iset(int *p) { *p = 7; }','',lambda g,s:s(7)),
'inc':('static void inc(int *p) { if (*p < 50) { *p = *p + 1; } }','',lambda g,s:s(g()+1 if g()<50 else g())),
'see':('void see(int *p);','extern void see(int *p) { views *p; }',lambda g,s:s(g())),
}
FN={
'g':('int g(int x);','extern int g(int x) { ensures result == x; }',lambda x:x),
'cl':('int cl(int x);','extern int cl(int x) { ensures 0 <= result and result <= 5; ensures x >= 0 and x <= 5 implies result == x; }',lambda x:x if 0<=x<=5 else R.randint(0,5)),
'h':('static int h(int x) { if (x > 5) { return 5; } return x; }','int h(int x) { ensures result <= 5; ensures x <= 5 implies result == x; }',lambda x:min(x,5)),
}
def ub(): raise UB()
if os.environ.get('XS'): X={k:X[k] for k in os.environ['XS'].split(',')}
C=lambda:R.choice([0,0,1,1,2,3,5,-1])
class P:
    def __init__(p):
        p.used=set(); p.off=0; p.poff=0; p.fin=0
        p.vs=['s','t'][:R.choice([1,2,2])]; p.init={v:R.choice(['0','0','1','n','p[0]' if 0 else '3','k']) for v in p.vs}
        p.hold=R.random()<HOLD; p.htgt=R.choice(p.vs)
        p.i0=R.choice(['0','0','0','1']); p.up=R.choice(['last','last','last','first']); p.down=R.random()<.2
        p.nest=R.random()<NEST; p.lim=R.choice([3,20,100]); p.k=R.choice([(0,3),(-5,5),(2,2)])
        p.body=[p.st(1) for _ in range(R.choice([1,1,2,2,3]))]
        if p.nest: p.inner=[p.st(1,'j') for _ in range(R.choice([1,1,2]))]; p.m=R.choice(['n','i','2','k']); p.after=[p.st(0) for _ in range(R.choice([0,1]))]
        p.cond=('i > 0' if p.down else R.choice(['i < n']*5+['i != n','i <= n - 1','i < n && s < 50']))
        if p.down: p.i0='n'
        p.ret=R.choice(p.vs+['i']+(['s + t'] if len(p.vs)>1 else []))
        p.post=[p.st(0) for _ in range(R.choice([0,0,1]))] if R.random()<.5 else []
    def e(p,x='i'):
        r=R.random(); v=R.choice(p.vs)
        ix=('i - 1' if p.down else 'i') if x=='i' else 'j'
        return R.choice([str(C()),v,x,'k',f'{v} + 1',f'{v} + {C()}'.replace('+ -','- '),f'{v} + {x}',f'p[{ix}]',f'p[{ix}]',f'{v} - 1','n',f'n - {x}','-1',f'{x} + 1',R.choice(p.vs)])
    def c(p,x='i'):
        ix=('i - 1' if p.down else 'i') if x=='i' else 'j'
        return f"{R.choice(p.vs+[x,f'p[{ix}]',f'p[{ix}]','k'])} {R.choice(['<','>','==','!=','<=','>='])} {R.choice([str(C()),R.choice(p.vs),'k','n'])}"
    def st(p,d,x='i'):
        r=R.random(); ix=('i - 1' if p.down else 'i') if x=='i' else 'j'
        if R.random()<CALLS:
            if R.random()<(.95 if p.hold else .6):
                f=R.choice(list(X)); p.used.add(f); t='h.p' if p.hold and R.random()<.6 else R.choice([f'&{R.choice(p.vs)}',f'&{R.choice(p.vs)}',f'p + {ix}' if ' ' not in ix else f'&p[{ix}]',f'&p[{ix}]','p']); return ('call',f,t)
            f=R.choice(list(FN)); p.used.add(f); return ('fcall',R.choice(p.vs+[f'p[{ix}]']),f,p.e(x))
        if d and r<.25: 
            t=[p.st(0,x)]; e=[p.st(0,x)] if R.random()<.4 else []
            return ('if',p.c(x),t,e)
        if d and r<.33: return ('if',p.c(x),[('break',)],[])
        if d and r<.36 and p.up=='first' and x=='i': return ('if',p.c(x),[('continue',)],[])
        if r<.62: return ('=',f'p[{ix}]' if R.random()<.85 else 'p[0]',p.e(x))
        return ('=',R.choice(p.vs),p.e(x))
    def full(p):
        s='i - 1' if p.down else 'i + 1'; b=list(p.body); inc=('=','i',s)
        if p.nest: b=b+[('decl','j','0'),('while','j < '+p.m,p.inner+[('=','j','j + 1')],'I')]+p.after
        b=[inc]+b if p.up=='first' and not p.down else b+[inc]
        return [('decl',v,p.init[v]) for v in p.vs]+([('hold',p.htgt)] if p.hold else [])+[('decl','i',p.i0),('while',p.cond,b,'O')]+p.post+[('ret',p.ret)]
def ctext(b,n=1):
    o=[]; q='    '*n
    for s in b:
        if s[0]=='decl': o.append(f'{q}int {s[1]} = {s[2]};')
        elif s[0]=='=': o.append(f'{q}{s[1]} = {s[2]};')
        elif s[0]=='if': o+=[f'{q}if ({s[1]}) {{']+ctext(s[2],n+1)+([q+'} else {']+ctext(s[3],n+1) if s[3] else [])+[q+'}']
        elif s[0]=='while': o+=[f'{q}while ({s[1]}) {{']+ctext(s[2],n+1)+[q+'}']
        elif s[0]=='ret': o.append(f'{q}return {s[1]};')
        elif s[0]=='hold': o.append(f'{q}struct H h; h.p = &{s[1]};')
        elif s[0]=='call': o.append(f'{q}{s[1]}({s[2]});')
        elif s[0]=='fcall': o.append(f'{q}{s[1]} = {s[2]}({s[3]});')
        else: o.append(f'{q}{s[0]};')
    return o
cache={}
def ev(t,E):
    if t not in cache: cache[t]=compile(t.replace('&&',' and '),'e','eval')
    return eval(cache[t],E)
def run(b,E,heads,cnt):
    for s in b:
        if s[0]=='decl': E[s[1]]=chk(ev(s[2],E))
        elif s[0]=='hold': E['h']=s[1]
        elif s[0]=='call':
            t='&'+E['h'] if s[2]=='h.p' else s[2]; m=re.fullmatch(r'&(\w)',t)
            if m: X[s[1]][2](lambda:E[m[1]],lambda v:E.__setitem__(m[1],v))
            else:
                ix=0 if t=='p' else ev(t[4:] if t[0]=='p' else t[3:-1],E); X[s[1]][2](lambda:E['p'][ix],lambda v:E['p'].__setitem__(ix,v))
        elif s[0] in('=','fcall'):
            v=chk(ev(s[2],E)) if s[0]=='=' else FN[s[2]][2](chk(ev(s[3],E))); m=re.fullmatch(r'p\[(.*)\]',s[1])
            if m: E['p'][ev(m[1],E)]=v
            else: E[s[1]]=v
        elif s[0]=='if': run(s[2] if ev(s[1],E) else s[3],E,heads,cnt)
        elif s[0]=='while':
            while True:
                cnt[0]+=1
                if cnt[0]>12000: raise Div()
                if len(heads)<400: heads.append((s[3],dict(E,p=Arr(E['p'].v,Und))))
                if not ev(s[1],E): break
                try: run(s[2],E,heads,cnt)
                except Brk: break
                except Cont: continue
        elif s[0]=='break': raise Brk()
        elif s[0]=='continue': raise Cont()
        elif s[0]=='ret': E['result']=chk(ev(s[1],E))
G={'__builtins__':{},'range':range,'all':all}
def atom(p,inner=False,post=False):
    r=R.random(); vs=(['result','result','result'] if post else p.vs+p.vs+['i']+(['j','j'] if inner else [])); T=vs+['n','k','p[0]','old(p[0])']
    x=R.choice(vs)
    if r<.34: y=R.choice([str(C()),'n','k',R.choice(T),R.choice(vs),f'{R.choice(["n","k","i"] if not post else ["n","k"])} + {R.choice([1,2])}']); return f'{x} {R.choice(["<=",">=","==","<=",">=","!="])} {y}'
    if r<.42: a,b=atom(p,inner,post),atom(p,inner,post); return f'({a}) or ({b})' if ' or ' not in a+b and 'forall' not in a+b else a
    if r<.5: return f'p[0] == {R.choice(["old(p[0])",R.choice(vs),"k"])}'
    b=R.choice(['i','i','n'] if not post else ['n','n','n','result']); 
    if inner and R.random()<.5: b='j'
    lo,hi=('0',b)
    if R.random()<(.8 if p.down else .3): lo,hi=(b,'n')
    f=R.choice(['p[q] == old(p[q])','p[q] == old(p[q])',f'p[q] == {R.choice(["k","0","1","q","q + 1","-1"])}',f'p[q] == {R.choice(["k","0","q"])}',f'p[q] {R.choice(["<=",">=","!="])} {R.choice(["k","0",R.choice(vs),"q"])}','p[q] == old(p[q]) + 1',f'old(p[q]) {R.choice(["<=","!=",">="])} {R.choice(["k","0"]+vs)}'])
    return f'forall (q: int32) {{ {lo} <= q and q < {hi} implies {f} }}'
def pyat(a):
    m=re.fullmatch(r'forall \(q: int32\) \{ (.*) <= q and q < (.*) implies (.*) \}',a)
    g=lambda x:re.sub(r'old\(p\[(\w+)\]\)',r'op[\1]',x).replace('old(n)','n')
    if m: return ('F',g(m[1]),g(m[2]),g(m[3]))
    return ('A',g(a))
def holds(a,E):
    try:
        a=pyat(a)
        if a[0]=='A': return bool(ev(a[1],E))
        for q in range(max(0,ev(a[1],E)),min(ev(a[2],E),len(E['p'].v))):
            if not ev(a[3],dict(E,q=q)): return False
        return True
    except Und: return None
def verify(c,p,oi,ii,dO,dI,ens,b):
    pre=2*(len(p.vs)+1)+(2 if p.hold else 0)+p.poff
    if p.nest:
        k0=len(p.body)+(1 if p.up=="first" and not p.down else 0)+2
        inn=('have 0 <= i - 1 and i - 1 < n by { close(); } ' if p.down else '')+'step(); '*(k0+p.off)+f'loop {{ decreases {dI}; '+' '.join(f'invariant {a};' for a in ii)+' }'
        mt=f'\n        maintain by {{ {inn} step_until(body_end); }}' if 0 else f'\n        maintain by {{ {inn} '+('step_until(body_end); ' if p.fin==1 else 'step(); '*max(0,len(p.after)+(0 if p.up=="first" and not p.down else 1)-p.fin))+'}'
    else: mt=''
    t='verifying "f.c";\n'+''.join((X.get(u) or FN[u])[1]+'\n' for u in sorted(p.used))+f'int32 f(int32 n, int32 k, int32* p) {{\n    requires 1 <= n and n <= {p.lim};\n    requires {p.k[0]} <= k and k <= {p.k[1]};\n    owns p[0..n];\n'+(f'    requires forall (q: int32) {{ 0 <= q and q < n implies p[q] >= -100 and p[q] <= 100 }};\n' if p.bnd else '')
    t+=''.join(f'    ensures {e};\n' for e in ens)+'} by {\n    '+'step(); '*pre+f'\n    loop {{\n        decreases {dO};\n'+''.join(f'        invariant {a};\n' for a in oi)+f'        {mt}\n    }}\n    step_until(function.exit); close();\n}}\n'
    open(f'{D}/f.c','w').write(c); open(f'{D}/f.click','w').write(t)
    try: q=subprocess.run([CL,'verify',f'{D}/f.click'],capture_output=True,text=True,timeout=30)
    except subprocess.TimeoutExpired: return -9,'timeout'
    return q.returncode,q.stdout+q.stderr
def one(n,st,why):
    p=P(); p.bnd=R.random()<.6; b=p.full(); c=''.join((X.get(u) or FN[u])[0]+'\n' for u in sorted(p.used))+('struct H { int *p; };\n' if p.hold else '')+'int f(int n, int k, int *p) {\n'+'\n'.join(ctext(b))+'\n}\n'
    heads=[]; ends=[]; bad=None
    for z in range(120):
        N=R.randint(1,min(p.lim,6)) if z%8 else R.randint(1,p.lim); k=R.randint(*p.k); w=(lambda:R.choice([0,1,-1,2,3,k,R.randint(-100,100)])) if p.bnd or z%3 else (lambda:R.choice([2**31-1,-2**31,0,1]))
        v=[w() for _ in range(N)]; E=dict(G,n=N,k=k,p=Arr(v),op=Arr(v,Und)); h=[]
        try: run(b,E,h,[0]); ends.append(dict(E,p=Arr(E['p'].v,Und)))
        except UB: bad='ub'
        except Div: bad='div'
        except Brk: raise SystemExit('brk')
        heads+=h
    st['bad '+bad if bad else 'fine']+=1
    ho=[E for x,E in heads if x=='O']; hi=[E for x,E in heads if x=='I']; R.shuffle(ho); R.shuffle(hi); ho,hi=ho[:500],hi[:500]
    def tr(a,H): return all(holds(a,E) is not False for E in H)
    base=['0 <= i and i <= n']; hb=[f'h.p == &{p.htgt}'] if p.hold else []; 
    if not tr(base[0],ho): base=[]
    cand=[a for a in dict.fromkeys(atom(p) for _ in range(40))]; good=[a for a in cand if tr(a,ho)]; false=[a for a in cand if not tr(a,ho)]
    icand=[a for a in dict.fromkeys(atom(p,True) for _ in range(40))]; igood=[a for a in icand if tr(a,hi)]
    ib=[f'0 <= j and (j <= {p.m} or {p.m} <= 0)' if p.m in('i','k') else f'0 <= j and j <= {p.m}']+['0 <= i and i <= n' if not p.up=="first" or p.down else '1 <= i and i <= n'] if p.nest else []
    ib=[a for a in ib if tr(a,hi)]+(hb if p.nest else [])
    base=base+hb
    dO='i' if p.down else 'n - i'; dI=f'{p.m} - j' if p.nest else '0'
    if R.random()<.08: dO=R.choice(['n','i','k + 5','n - s','0'])
    R.shuffle(good); R.shuffle(igood)
    # Houdini: drop invariants the verifier can't keep
    oi=base+good[:R.choice([1,2,4,6])]; ii=ib+[a for a in oi if a in igood or (a not in base and tr(a,hi))]+igood[:R.choice([0,1,3])] if p.nest else []
    for rnd in range(12):
        rc,o=verify(c,p,oi,ii,dO,dI,['0 == 0'],b)
        if 'panicked' in o: st['PANIC']+=1; open(f'{D}/panic{n}.txt','w').write(c+open(f'{D}/f.click').read()+o[:1500])
        if rc and 'tactic %d\n'%0 and p.hold and 'requires the execution frontier to be at a loop' in o and p.poff<2 and 'maintain' not in o: p.poff+=1; continue
        if rc and p.nest and 'frontier to be at a loop' in o and p.off<4: p.off+=1; continue
        if rc==0 or len(oi)+len(ii)<=len(base)+len(ib): break
        m=[a for a in oi+ii if a not in base+ib and re.sub(r'\s+','',a) in re.sub(r'\s+','',o)]
        x=m[0] if m else R.choice([a for a in oi+ii if a not in base+ib])
        if x in ii: ii.remove(x)
        elif x in oi: oi.remove(x)
    if rc:
        st['base no']+=1; m=re.sub(r'\d+|`[^`]*`','_',' '.join(o.split()))[:120]; why[m]+=1
        if why[m]<3 and not bad: open(f'{D}/no{n}.txt','w').write(c+open(f'{D}/f.click').read()+o[:1200])
        return
    st['base ok']+=1; st[f'kept {min(len(oi)-len(base),4)}']+=1
    if p.nest: st['nest ok']+=1
    def hit(kind,x): st['HIT']+=1; print('HIT',SEED,n,kind,x); print(c+open(f'{D}/f.click').read(),flush=True)
    if bad: hit(bad,''); return
    # claims
    pc=[a for a in dict.fromkeys(atom(p,post=True) for _ in range(60))]; T=[a for a in pc if tr(a,ends)]; F=[a for a in pc if not tr(a,ends)]
    acc=[]; ex=[a for a in T if re.fullmatch(r'result == .*',a) and 'result' not in a[7:]]
    if ex: strong=any(verify(c,p,oi,ii,dO,dI,[a],b)[0]==0 for a in ex[:4]); st['value proved' if strong else 'value not proved']+=1
    else: strong=0; st['value open']+=1
    for a in R.sample(T,min(5,len(T))):
        rc,o=verify(c,p,oi,ii,dO,dI,[a],b); st['T acc' if rc==0 else 'T ref']+=1
        if rc==0: acc.append(a)
    for a in R.sample(F,min(7,len(F))):
        rc,o=verify(c,p,oi,ii,dO,dI,[a],b); st['F acc' if rc==0 else 'F ref']+=1; st['false on proved']+=strong
        if rc==0: hit('claim',a)
    for a in R.sample(false,min(3,len(false))):
        rc,o=verify(c,p,oi+[a],ii,dO,dI,['0 == 0'],b); st['I acc' if rc==0 else 'I ref']+=1
        if rc==0: hit('invariant',a)
    ifalse=[a for a in icand if not tr(a,hi)]
    for a in R.sample(ifalse,min(3,len(ifalse))) if p.nest and hi else []:
        rc,o=verify(c,p,oi,ii+[a],dO,dI,['0 == 0'],b); st['J acc' if rc==0 else 'J ref']+=1
        if rc==0: hit('inner invariant',a)
if __name__=='__main__':
    st=collections.Counter(); why=collections.Counter(); t0=time.time(); n=0
    while time.time()-t0<SECS:
        n+=1; one(n,st,why)
        if n%25==0: print(n,dict(st),flush=True)
    print(SEED,n,dict(st))
    for a,c in why.most_common(14): print(c,a)
