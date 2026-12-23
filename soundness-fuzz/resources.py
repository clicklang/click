# Resource fuzzer: layers of declared resources over one cell, moved by verified functions whose bodies run for real.
import random,subprocess,sys,time,os,collections
CL,SEED,SECS=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); R=random.Random(SEED); D=f'rrun{SEED}'; os.makedirs(D,exist_ok=True)
G=float(os.environ.get('G','.25'))
class P: pass
def gen():
    p=P(); p.n=n=R.choice([1,2,2,2,3]); p.ops=None; p.L=[]
    for i in range(1,n+1): p.L.append((R.choice(['owns','views']),R.random()<.5,R.random()<G,R.random()<.15))   # mode, extra cell, guard, number
    p.zs=[i for i in range(1,n+1) if p.L[i-1][1]]; p.g=any(l[2] for l in p.L)
    p.fn={}; ops=[]
    def args(i): return [f'z{j}' for j in p.zs if j<=i]+(['g'] if any(l[2] for l in p.L[:i]) else [])
    p.args=args
    def sig(i): return ', '.join(['int *q']+[f'int *{a}' if a[0]=='z' else 'int g' for a in args(i)])
    def rs(i): return 'v(q)' if i==0 else f'L{i}('+', '.join(['q']+args(i))+')'
    p.rs=rs
    p.known=R.random()<.6   # is the guard known in the callee
    def gr(i): return ['requires g != 0;'] if 'g' in args(i) and p.known else []
    def up(a,b,m,fr):
        name=f'up{a}{b}{m[0]}{"f" if fr else ""}'
        cl=[f'{m} {rs(a)}{" as input" if fr and m!="owns" else ""};']+[f'consumes *z{j};' for j in p.zs if a<j<=b]+[f'produces {rs(b)}{" from input" if fr else ""};']+gr(b)
        p.fn[name]=(f'void {name}({sig(b)}) {{ }}',f'void {name}({sig(b)}) {{ {" ".join(cl)} }} by {{ {" ".join(f"fold({rs(i)});" for i in range(a+1,b+1))} step_until(function.exit); close(); }}')
        ops.append(('up',b,name))
    def get(i,m):
        name=f'get{i}{m[0]}'; pr=[]; own=m!='views'
        for j in range(i,-1,-1):
            pr.append(('unfold' if own else 'observe')+f'({rs(j)});')
            if j and p.L[j-1][0]=='views': own=False
        if m=='owns': pr=[x.replace('unfold','observe') for x in pr]
        p.fn[name]=(f'int {name}({sig(i)}) {{ return *q; }}',f'int {name}({sig(i)}) {{ {m} {rs(i)}; {" ".join(gr(i))} ensures result == 42; }} by {{ {" ".join(pr)} step(); close(); }}')
        ops.append(('get',i,name))
    def end(i):
        name=f'end{i}'; p.fn[name]=(f'void {name}({sig(i)}) {{ }}',f'void {name}({sig(i)}) {{ consumes {rs(i)}; }}'); ops.append(('end',i,name))
    def down(i,j):
        name=f'down{i}{j}'; back=[f'produces *z{k};' for k in p.zs if j<k<=i]
        p.fn[name]=(f'void {name}({sig(i)}) {{ }}',f'void {name}({sig(i)}) {{ consumes {rs(i)}; produces {rs(j)}; {" ".join(back+gr(i))} }} by {{ {" ".join(f"unfold({rs(k)});" for k in range(i,j,-1))} step_until(function.exit); close(); }}')
        ops.append(('down',i,name))
    M=['views','consumes','owns']
    for a in range(n):
        for b in range(a+1,n+1):
            for m in M:
                for fr in ([0,1] if m!='owns' and p.L[b-1][0]=='views' and (m=='views' or any(l[0]=='views' for l in p.L[:a])) else [0]): up(a,b,m,fr)
    for i in range(n+1):
        for m in M: get(i,m)
        if i: end(i); [down(i,j) for j in range(i)]
    p.fn['set']=('void set(int *q) { *q = 7; }','void set(int *q) { consumes v(q); produces *q; } by { unfold(v(q)); step_until(function.exit); close(); }'); ops.append(('set',0,'set'))
    # keep the functions that verify alone
    p.all=list(ops); allfn=dict(p.fn); p.pool=[]; p.ops=None
    for o in p.all:
        p.fn={o[2]:allfn[o[2]]}
        if os.environ.get('HIDE') and o[0]=='up' and not o[2].endswith('f') and any(l[0]=='views' for l in p.L[:o[1]]): continue
        if verify(*render(p))[0]==0: p.pool.append(o)
    p.allfn=allfn
    return p
def caller(p):
    pool=p.pool+[('store',0,None),('unfold0',0,None)]
    k={x:[o for o in pool if o[0]==x] for x in('up','get','end','down','set','store','unfold0')}
    if not k['up'] or not k['get']: return None
    ops=[]; held=collections.Counter({0:1}); used=set()
    def src(o): return int(o[2][2]) if o[0]=='up' else o[1]
    def ok(o):
        if o[0]=='store': return held['cell']>0 or held[0]>0
        if held[src(o)]<1: return False
        return not(o[0]=='up' and any(z in used for z in p.zs if src(o)<z<=o[1]))
    def do(o):
        a=src(o)
        if o[0]=='up':
            if 'c' in o[2][4:]: held[a]-=1
            held[o[1]]+=1; used.update(z for z in p.zs if a<z<=o[1])
        elif o[0]=='get':
            if o[2].endswith('c'): held[a]-=1
        elif o[0]=='end': held[a]-=1
        elif o[0]=='down': held[a]-=1; held[int(o[2][5])]+=1
        elif o[0]=='set': held[0]-=1; held['cell']+=1
        elif o[0]=='store' and not held['cell']: held[0]-=1; held['cell']+=1
        ops.append(o)
    W={'up':5,'get':1.5,'end':1,'down':1,'set':1.2,'store':.8}
    for _ in range(R.choice([2,3,3,4,5,6])):
        c=[o for x in W for o in k[x] if ok(o) and not(x in('set','store') and held['cell'])]
        if not c: break
        do(R.choices(c,[W[o[0]]/len([q for q in c if q[0]==o[0]]) for o in c])[0])
    g=[o for o in k['get'] if ok(o)]
    if not g: return p if False else caller(p)
    top=max(o[1] for o in g); ops.append(R.choice([o for o in g if o[1]==top] if R.random()<.7 else g))
    p.ops=ops; p.bad=any(o[0] in('set','store') for o in ops); p.fn={o[2]:p.allfn[o[2]] for o in ops if o[2]}
    return p
def render(p):
    rs,args=p.rs,p.args; c=''; k='verifying "f.c";\nresource v(q: int32*) { owns *q; fact *q == 42; }\n'
    for i,(m,x,g,num) in enumerate(p.L,1):
        b=(f'owns *z{i}; ' if x else '')
        inner=f'{m} {rs(i-1)};'
        k+=f'resource L{i}('+', '.join(['q: int32*']+[f'{a}: int32*' if a[0]=='z' else 'g: int32' for a in args(i)])+f') {{ {"if g != 0 { "+b+inner+" }" if g else b+inner} }}\n'
    for a,b in p.fn.values(): c+=a+'\n'; k+=b+'\n'
    if p.ops is None: return c,k
    top=['int *q']+[f'int *z{j}' for j in p.zs]+(['int g'] if p.g else [])
    st=[f'*z{j} = 0;' for j in p.zs]+['*q = 42;']; pr=[f'step_until(statement({len(st)}).entry);','fold(v(q));']
    for o,i,nm in p.ops[:-1]:
        if o=='store': pr+=[f'step_until(statement({len(st)}).entry);','unfold(v(q));']; st.append('*q = 7;'); continue
        call=f'{nm}('+', '.join(['q']+(args(i) if o!='set' else []))+');'
        st.append(call)
    o,i,nm=p.ops[-1]; st.append(f'return {nm}('+', '.join(['q']+args(i))+');')
    c+=f'int run({", ".join(top)}) {{ {" ".join(st)} }}\n'
    ce=['q']+[f'z{j}' for j in p.zs]
    sep=[f'requires separate(memory({ce[a]}[0..1]), memory({ce[b]}[0..1]));' for a in range(len(ce)) for b in range(a+1,len(ce))]
    if len(ce)>2: sep.append('requires separate(memory(q[0..1]), '+' * '.join(f'memory({x}[0..1])' for x in ce[1:])+');')
    k+=f'int run({", ".join(top)}) {{ {" ".join(sep+[f"consumes *{x};" for x in ce]+(["requires g != 0;"] if p.g else []))} ensures result == 42; }} by {{ {" ".join(pr)} step_until(function.exit); close(); }}\n'
    return c,k
def verify(c,k):
    open(f'{D}/f.c','w').write(c); open(f'{D}/f.click','w').write(k)
    try: q=subprocess.run([CL,'verify',f'{D}/f.click'],capture_output=True,text=True,timeout=60)
    except subprocess.TimeoutExpired: return -9,'timeout'
    return q.returncode,q.stdout+q.stderr
if __name__=='__main__':
    st=collections.Counter(); t0=time.time(); seen=set(); sm=collections.Counter(); batch=0; cf={}
    while time.time()-t0<SECS:
        if not batch:
            q=gen(); st['configs']+=1; st['functions']+=len(q.pool); batch=60
            nm='/'.join(m+('+z' if x else '')+('+if' if g else '') for m,x,g,_ in q.L)+(' known' if q.known else '')
            cf[nm]=' '.join(o[2] for o in q.pool)
        batch-=1; p=caller(q)
        if not p: batch=0; continue
        c,k=render(p)
        if (c,k) in seen: st['dup']+=1; continue
        seen.add((c,k)); rc,o=verify(c,k); f='F' if p.bad else 'T'
        if 'panicked at' in o: st['PANIC']+=1; open(f'{D}/panic{len(seen)}.txt','w').write(c+k+o[:1500])
        st[f+(' ACCEPT' if rc==0 else ' refused')]+=1
        if rc:
            ls=[l for l in o.splitlines() if l.strip()]; key=f+' '+' | '.join(x.strip() for x in ls[:4])[:170]; sm[key]+=1
            if sm[key]<=3: open(f'{D}/{f}{len(seen)}.txt','w').write(c+k+o[:1500])
        elif p.bad: print('HIT',SEED,len(seen),'steps',len(p.ops),'/'.join(m+('+z' if x else '')+('+if' if g else '') for m,x,g,_ in p.L),' '.join(x[2] or x[0] for x in p.ops)); print(c+k,flush=True)
    print(SEED,len(seen),dict(st))
    for a,b in sm.most_common(14): print(b,a)

    for a,b in sorted(cf.items()): print('CFG',a,':',b)
