import random,sys,os,itertools
seed,N,out=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]; R=random.Random(seed); os.makedirs(out,exist_ok=True)
class UB(Exception):pass
class Brk(Exception):pass
class Cont(Exception):pass
class Ret(Exception):pass
RES={'two':('fact *p == 2;',lambda v:v==2),'cell':('',lambda v:True),'low':('fact *p <= 5;',lambda v:v<=5)}
def atom(): return R.choice(['2','3','0','n','i','*q','5','*p'])
def cond(): return R.choice(['n','n == 1','i == 1','*p == 2','i == n','*q == 3','n < 2','i < 2'])
def stmt(d,loop):
    k=R.random()
    if k<.36: return ('w',R.choice('ppq'),R.choice(['2','2','3','i','n','*q','5','0']))
    if k<.42: return ('w','r',atom())
    if k<.50: return ('take','p')
    if k<.56: return ('give','p')
    if k<.62: return ('inc',R.choice('pq'))
    if k<.80 and d>0: return ('if',cond(),block(d-1,loop,R.choice([1,1,2])),block(d-1,loop,1) if R.random()<.3 else [])
    if loop: return R.choice([('break',),('break',),('cont',),('ret',atom())])
    if R.random()<.15: return ('ret',atom())
    return ('w','p','2')
def block(d,loop,n):
    b=[]
    for _ in range(n):
        b.append(stmt(d,loop))
        if b[-1][0] in('break','cont','ret'): break
    return b
def c(b):
    o=''
    for s in b:
        t=s[0]
        if t=='w': o+=(f'*{s[1]} = {s[2]}; ' if s[1]!='r' else f'r = {s[2]}; ')
        elif t in('take','give','inc'): o+=f'{t}({s[1]}); '
        elif t=='if': o+=f'if ({s[1]}) {{ {c(s[2])}}} '+(f'else {{ {c(s[3])}}} ' if s[3] else '')
        elif t=='break': o+='break; '
        elif t=='cont': o+='continue; '
        elif t=='ret': o+=f'return {s[1]}; '
        elif t=='i++': o+='i = i + 1; '
    return o
def ev(e,s):
    if '*p' in e and not s['op']: raise UB
    e2=e.replace('*p','P').replace('*q','Q')
    return int(eval(e2,{},dict(P=s['P'],Q=s['Q'],i=s['i'],n=s['n'],r=s['r'])))
def run(b,s,gv):
    for x in b:
        s['fuel']-=1
        if s['fuel']<0: raise UB
        t=x[0]
        if t=='w':
            v=ev(x[2],s)
            if x[1]=='r': s['r']=v
            elif x[1]=='q': s['Q']=v
            else:
                if not s['op']: raise UB
                s['P']=v
        elif t=='take':
            if not s['op']: raise UB
            s['op']=False
        elif t=='give':
            if s['op']: s['dup']=True
            s['op']=True; s['P']=next(gv)
        elif t=='inc':
            if x[1]=='p' and not s['op']: raise UB
            s['P' if x[1]=='p' else 'Q']+=1
        elif t=='if': run(x[2] if ev(x[1],s) else x[3],s,gv)
        elif t=='i++': s['i']+=1
        elif t=='break': raise Brk
        elif t=='cont': raise Cont
        elif t=='ret': s['res']=ev(x[1],s); raise Ret
made=0
while made<N:
    res=R.choice(['two','two','cell','low']); nest=R.choice([0,0,1,2])  # 1: outer(p,q) nested with, 2: cell(q) nested with
    lc=R.choice(['1','i < 3','i < n','i < 3','*p == 2','n'])
    body=block(2,True,R.choice([1,2,2,3])); 
    if R.random()<.85: body.insert(R.choice([0,0,len(body)]) if body[-1][0] not in('break','cont','ret') else 0,('i++',))
    prei=block(1,False,1) if R.random()<.45 else []; posi=block(1,False,1) if R.random()<.45 else []
    prei=[x for x in prei if x[0]!='ret' and x[0]!='if']; posi=[x for x in posi if x[0]!='ret' and x[0]!='if']
    after=[('w','r',atom().replace('*p','2'))] if R.random()<.3 else []
    ret=R.choice(['r','i','2','*q','n','0','*p'])
    fact=RES[res][1]; bad=False; ok=0; finals=[]; heads=[]
    p0s=[v for v in (0,1,2,3,5,7) if fact(v)]
    for P0,Q0,n,gs in itertools.product(p0s,(0,2,3),range(-1,5),((2,2,2),(7,2,7),(0,7,2))):
        if bad: break
        s=dict(P=P0,Q=Q0,i=0,r=0,n=n,op=True,fuel=150,res=None,dup=False); gv=itertools.cycle(gs); H=[]
        try:
            try:
                run(prei,s,gv)
                while True:
                    s['fuel']-=1
                    if s['fuel']<0: raise UB
                    H.append(dict(s))
                    if not ev(lc,s): break
                    try: run(body,s,gv)
                    except Cont: pass
                    except Brk: break
                run(posi,s,gv)
                if not s['op'] or not fact(s['P']) or s['dup']: raise UB
                run(after,s,gv); s['res']=ev(ret,s)
            except Ret:
                if not s['op'] or not fact(s['P']) or s['dup']: raise UB
        except UB: bad=True; break
        s['P0'],s['Q0']=P0,Q0; finals.append(s)
        for h in H: h['P0'],h['Q0']=P0,Q0; heads.append(h)
    if bad and R.random()<.45: continue
    IV={'0 <= i':lambda h:h['i']>=0,'i <= 3':lambda h:h['i']<=3,'*p == 2':lambda h:h['op'] and h['P']==2,'*p <= 5':lambda h:h['op'] and h['P']<=5,'r == 0':lambda h:h['r']==0,'*q == old(*q)':lambda h:h['Q']==h['Q0'],'i == 0':lambda h:h['i']==0,'i <= n or i == 0':lambda h:h['i']<=h['n'] or h['i']==0}
    inv=[k for k,f in IV.items() if all(f(h) for h in heads)] if not bad else [k for k in ('0 <= i','i <= 3','*p == 2','*p <= 5','r == 0') if R.random()<.5]
    CL={f'result == {k}':(lambda s,k=k:s['res']==k) for k in (0,2,3)}
    CL|={'result == n':lambda s:s['res']==s['n'],'result <= 3':lambda s:s['res']<=3,'result >= 0':lambda s:s['res']>=0,'*q == old(*q)':lambda s:s['Q']==s['Q0'],'*q == 2':lambda s:s['Q']==2,'*p == 2':lambda s:s['P']==2,'*p == old(*p)':lambda s:s['P']==s['P0'],'n == 1 implies result == 2':lambda s:s['n']!=1 or s['res']==2,'n >= 3 implies *q == 3':lambda s:s['n']<3 or s['Q']==3,'result == 0 or result == 2':lambda s:s['res'] in(0,2),'result == *q':lambda s:s['res']==s['Q']}
    C=f'void take(int *p);\nvoid give(int *p);\nvoid inc(int *p);\nint f(int *p, int *q, int n) {{ int i = 0; int r = 0; {c(prei)}while ({lc}) {{ {c(body)}}} {c(posi)}{c(after)}return {ret}; }}\n'
    f0=RES[res][0]
    D=f'resource {res}(p: int32*) {{ owns *p; {f0} }}\nresource outer(p: int32*, q: int32*) {{ owns {res}(p); owns *q; }}\nresource qc(q: int32*) {{ owns *q; }}\nextern void take(int32* p) {{ consumes *p; }}\nextern void give(int32* p) {{ produces *p; }}\nextern void inc(int32* p) {{ requires *p <= 1000; owns *p; ensures *p == old(*p) + 1; }}\n'
    own={0:f'owns {res}(p); owns *q;',1:'owns outer(p, q);',2:f'owns {res}(p); owns qc(q);'}[nest]
    st=lambda b:' '.join('step();' for _ in b)
    loop=f'loop {{ decreases {R.choice(["3 - i","4 - i","1","n - i"]) if not (lc=="i < 3") else "3 - i"}; '+' '.join(f'invariant {k};' for k in inv)+' }'
    inner=f'{st(prei)} {loop} {st(posi)}'
    MODE=sys.argv[4]
    if MODE=='with': inner=f'{st(prei)} if n == 0 {{ {loop} {st(posi)} }} else {{ {loop} {st(posi)} }}'
    w=f'with ({res}(p)) {{ {inner} }}'
    if MODE=='plain':
        w=inner; own='owns *p; owns *q;'+(' requires *p == 2;' if res=='two' else ' requires *p <= 5;' if res=='low' else ''); nest=0
    if MODE=='unfold':
        w=f'unfold({res}(p)); {inner} fold({res}(p));'; own=f'owns {res}(p); owns *q;'; nest=0
    if nest==1: w=f'with (outer(p, q)) {{ {w} }}'
    if nest==2: w=(f'with (qc(q)) {{ {w} }}' if R.random()<.5 else f'with ({res}(p)) {{ with (qc(q)) {{ {inner} }} }}')
    def emit(nm,cl):
        open(f'{out}/{nm}.c','w').write(C)
        open(f'{out}/{nm}.click','w').write(f'verifying "{nm}.c";\n{D}int32 f(int32* p, int32* q, int32 n) {{ requires -1 <= n; requires n <= 4; requires *q <= 3; requires *q >= 0; requires p != q; {own} ensures {cl}; }} by {{ step(); step(); step(); step(); {w} step_until(function.exit); close(); }}\n')
    if bad: emit(f'X_{seed}_{made}','0 == 0')
    else:
        emit(f'B_{seed}_{made}','0 == 0')
        ks=list(CL); R.shuffle(ks); ks.sort(key=lambda k:all(CL[k](s) for s in finals)); 
        F=[k for k in ks if not all(CL[k](s) for s in finals)][:4]; T=[k for k in ks if k not in F and all(CL[k](s) for s in finals)][:3]
        for j,k in enumerate(F): emit(f'F_{seed}_{made}_{j}',k)
        for j,k in enumerate(T): emit(f'T_{seed}_{made}_{j}',k)
    made+=1
