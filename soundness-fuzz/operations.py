# Operation fuzzer: a caller made of random calls to extern functions, judged against an adversary that does anything the contracts allow.
import random,subprocess,sys,time,os,collections,re
CL,SEED,SECS=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); R=random.Random(SEED); D=f'irun{SEED}'; os.makedirs(D,exist_ok=True)
K=[1,2,3,5,7]; anyv=lambda r:r.choice(K+[0,9,r.randint(-99,99)])
class Skip(Exception): pass
class Undef(Exception): pass
TYPES='''struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
'''
class Mem:
    def __init__(s,r): s.r=r; s.v={}; s.own=set(); s.rd=set(); s.alloc=set(); s.free=[]; s.n=0
    def new(s,x=None): s.n+=1; c=('c',s.n); s.v[c]=anyv(s.r) if x is None else x; s.own.add(c); return c
    def any(s,x=None):   # an address not currently held: fresh, or one given away earlier
        f=[c for c in s.free if c not in s.own]
        if f and s.r.random()<.5: c=s.r.choice(f); s.own.add(c); s.v[c]=anyv(s.r) if x is None else x; return c
        return s.new(x)
    def need(s,c):
        if c not in s.own: raise Undef
    def see(s,c):
        if c not in s.own and c not in s.rd: raise Undef
# op: name -> (C declaration, click contract). Built per program so that ensures vary.
class Prog:
    def __init__(p):
        p.ext={}; p.body=[]; p.sim=[]; p.ints=[]; p.ptrs=[]; p.par=[]; p.cl=[]; p.req=[]; p.init=[]; p.nv=0; p.end=[]
        p.consumed=set(); p.k=set(); p.defs=[]
    def nm(p,x): p.nv+=1; return f'{x}{p.nv}'
    def e(p,name,c,k): p.ext[name]=(c,k)
    def c(p): v=R.choice(K); p.k.add(v); return v
    # every pointer variable: (text, evaluator env->cell)
def gen():
    p=Prog()
    def local(k=None):
        n=p.nm('x'); k=p.c() if k is None else k; p.body.append(f'int {n} = {k};')
        def s(E,m,n=n,k=k): E['&'+n]=m.new(k)
        p.sim.append(s); p.ptrs.append(('&'+n,lambda E,n=n:E['&'+n],'local')); p.ints.append((n,lambda E,m,n=n:m.v[E['&'+n]]))
    def param():
        n=p.nm('o'); p.par.append((f'int *{n}',f'int *{n}')); p.cl.append(f'owns *{n};')
        r=p.c() if R.random()<.6 else None
        if r is not None: p.req.append(f'requires *{n} == {r};')
        def s(E,m,n=n,r=r): E[n]=m.new(r); E['old *'+n]=m.v[E[n]]
        p.init.append(s); p.ptrs.append((n,lambda E,n=n:E[n],'param')); p.olds.append('*'+n)
    p.olds=[]
    def uparams():
        a,b=p.nm('a'),p.nm('b'); ra,rb=(p.c() if R.random()<.5 else None),(p.c() if R.random()<.5 else None)
        for n,r in((a,ra),(b,rb)):
            p.par.append((f'struct u *{n}',f'struct u *{n}')); full=R.random()<.3
            p.cl+= [f'owns *{n};'] if full else [f'owns {n}->tag;',f'owns {n}->w.i;']; r is None or p.req.append(f'requires {n}->w.i == {r};')
            if R.random()<.4: p.req.append(f'requires {n}->tag == {p.c()};'); tv=int(p.req[-1].split('== ')[1][:-1])
            else: tv=None
            def s(E,m,n=n,r=r,tv=tv): E[n+'.i']=m.new(r); E[n+'.t']=m.new(tv); E[f'old {n}->w.i']=m.v[E[n+'.i']]; E[f'old {n}->tag']=m.v[E[n+'.t']]
            p.init.append(s)
        p.us=[a,b]; p.olds+=[f'{n}->{l}' for n in(a,b) for l in('w.i','tag')]
        for n in(a,b):
            p.ints.append((f'{n}->w.i',lambda E,m,n=n:m.v[E[n+'.i']])); p.ints.append((f'{n}->tag',lambda E,m,n=n:m.v[E[n+'.t']]))
            p.ptrs.append((f'&{n}->w.i',lambda E,n=n:E[n+'.i'],'param')); p.ptrs.append((f'&{n}->tag',lambda E,n=n:E[n+'.t'],'param'))
    p.us=[]
    def ptr(): 
        if not p.ptrs: raise Skip
        return R.choice(p.ptrs[-4:] if R.random()<.6 else p.ptrs)
    def o_mk():
        v=p.nm('b'); f=R.choice(['mk','mkk','zero','any','anyk','cal'])
        k=p.c(); 
        d={'mk':('allocates(result, 4); produces *result;',1,None),'mkk':(f'allocates(result, 4); produces *result; ensures *result == {k};',1,k),'zero':('allocates(result, 4); produces *result; ensures *result == 0;',1,0),
           'any':('produces *result;',0,None),'anyk':(f'produces *result; ensures *result == {k};',0,k),'cal':(None,1,None)}[f]
        if f=='cal': f,d='mk',('allocates(result, 4); produces *result;',1,None)
        nme=f+(str(k) if d[2] is k and k in K and f in('mkk','anyk') else '')
        p.e(nme,f'int *{nme}(void);',f'extern int *{nme}() {{ {d[0]} }}'); p.body.append(f'int *{v} = {nme}();')
        def s(E,m,v=v,d=d):
            E[v]=m.any(d[2])
            if d[1]: m.alloc.add(E[v]); E['tok '+v]=1
        p.sim.append(s); p.ptrs.append((v,lambda E,v=v:E[v],'heap' if d[1] else 'loose')); 
    def o_store():
        t,ev,_=ptr(); k=p.c(); p.body.append(f'*{t if t[0]!="&" else "("+t+")"} = {k};')
        def s(E,m): c=ev(E); m.need(c); m.v[c]=k
        p.sim.append(s)
    def o_setx():
        if not p.ints: raise Skip
        c=[i for i in p.ints if i[0][0]=='x' or '->' in i[0]]
        if not c: raise Skip
        n,_=R.choice(c); q=[t for t in p.ptrs if t[0]=='&'+n]; k=p.c(); p.body.append(f'{n} = {k};')
        if not q: raise Skip
        ev=q[0][1]
        def s(E,m): a=ev(E); m.need(a); m.v[a]=k
        p.sim.append(s)
    def o_touch():
        t,ev,_=ptr(); k=p.c() if R.random()<.5 else None; n='touch'+(str(k) if k is not None else '')
        p.e(n,f'void {n}(int *a);',f'extern void {n}(int *a) {{ owns *a;{f" ensures *a == {k};" if k is not None else ""} }}'); p.body.append(f'{n}({t});')
        def s(E,m): c=ev(E); m.need(c); m.v[c]=anyv(m.r) if k is None else k
        p.sim.append(s)
    def o_cp():
        a,b=ptr(),ptr(); 
        if a[0]==b[0]: raise Skip
        ow=R.random()<.5
        n='cpo' if ow else 'cp'
        p.e(n,f'void {n}(int *a, int *b);',f'extern void {n}(int *a, int *b) {{ owns *a; {"owns" if ow else "views"} *b; ensures *a == old(*b); }}'); p.body.append(f'{n}({a[0]}, {b[0]});')
        def s(E,m):
            x,y=a[1](E),b[1](E); m.need(x); m.need(y) if ow else m.see(y)
            if x==y: raise Undef
            o=m.v[y]
            if ow: m.v[y]=anyv(m.r)
            m.v[x]=o
        p.sim.append(s)
    p.taken=[]; p.loop=None; p.tail=[]
    AR=float(os.environ.get('AR','.6')); p.arr=[]; p.ix=[]
    def newix(N):
        n=p.nm('i'); p.par.append((f'int {n}',f'int {n}')); p.req.append(f'requires 0 <= {n} and {n} < {N};')
        def s(E,m): E[n]=m.r.randrange(N)
        p.init.append(s); p.ix.append((n,N)); p.ints.append((n,lambda E,m:E[n]))
    def idx(N):
        c=[(n,M) for n,M in p.ix if M<=N]
        if c and R.random()<.6:
            n,M=R.choice(c); r=R.random()
            if r<.6: return n,lambda E:E[n]
            return f'{M-1} - {n}',lambda E:M-1-E[n]
        k=R.randrange(N); return str(k),lambda E:k
    def elem(a=None):
        n,N=a or R.choice(p.arr); t,f=idx(N); ev=lambda E:E[n][f(E)]
        r=R.random(); txt=f'&{n}[{t}]' if r<.75 else (f'({n} + {t})' if ' ' not in t else f'({n} + ({t}))')
        p.ptrs.append((txt,ev,p.kind[n])); p.ints.append((f'{n}[{t}]',lambda E,m:(m.see(ev(E)),m.v[ev(E)])[1]))
    p.kind={}
    def larr():
        n=p.nm('x'); N=R.choice([2,3,4]); ks=[p.c() for _ in range(N)]; p.body.append(f'int {n}[{N}] = {{{", ".join(map(str,ks))}}};')
        def s(E,m): E[n]=[m.new(k) for k in ks]
        p.sim.append(s); p.arr.append((n,N)); p.kind[n]='local'
    def parr():
        n=p.nm('o'); N=R.choice([2,3,4]); p.par.append((f'int *{n}',f'int *{n}')); p.cl.append(f'owns {n}[0..{N}];'); rs={i:p.c() for i in range(N) if R.random()<.4}
        for i,k in rs.items(): p.req.append(f'requires {n}[{i}] == {k};')
        def s(E,m):
            E[n]=[m.new(rs.get(i)) for i in range(N)]
            for i in range(N): E[f'old {n}[{i}]']=m.v[E[n][i]]
        p.init.append(s); p.arr.append((n,N)); p.kind[n]='param'; p.olds+=[f'{n}[{i}]' for i in range(N)]
    def o_el():
        if not p.arr: raise Skip
        elem()
    def o_fill():
        if not p.arr: raise Skip
        n,N=R.choice(p.arr); L=R.randint(1,N); at=R.randint(0,N-L); k=p.c() if R.random()<.7 else None; f='fill'+(str(k) if k is not None else '')
        p.e(f,f'void {f}(int *a, int n);',f'extern void {f}(int *a, int n) {{ requires n >= 0; owns a[0..n];{f" ensures forall (j: int32) {{ 0 <= j and j < n implies a[j] == {k} }};" if k is not None else ""} }}')
        p.body.append(f'{f}({n if not at else f"{n} + {at}"}, {L});')
        def s(E,m):
            for c in E[n][at:at+L]: m.need(c); m.v[c]=anyv(m.r) if k is None else k
        p.sim.append(s)
    def expr():
        if not p.ints: raise Skip
        a,fa=R.choice(p.ints)
        def ck(v):
            if not -2**31<=v<2**31: raise Undef
            return v
        def b():
            if R.random()<.5 or len(p.ints)<2: k=R.choice([1,2,3,7,8,31,100,255,256]); return str(k),lambda E,m:k
            return R.choice(p.ints)
        o=R.choice(['+','-','*','&','|','^','uc','sc','us','<','==','?','neg','~','/','%','>>','u>>','u<','min','l'])
        t,fb=b(); k=R.choice([2,3,5,7,16]); sg=lambda v,w:(v+(1<<w-1))%(1<<w)-(1<<w-1); td=lambda x,y:(abs(x)//y)*(1 if x>=0 else -1)
        return {'+':(f'{a} + {t}',lambda E,m:ck(fa(E,m)+fb(E,m))),'-':(f'{a} - {t}',lambda E,m:ck(fa(E,m)-fb(E,m))),'*':(f'{a} * {k}',lambda E,m:ck(fa(E,m)*k)),
         '&':(f'{a} & {t}',lambda E,m:fa(E,m)&fb(E,m)),'|':(f'{a} | {t}',lambda E,m:fa(E,m)|fb(E,m)),'^':(f'{a} ^ {t}',lambda E,m:fa(E,m)^fb(E,m)),
         'uc':(f'(unsigned char)({a} + {t})',lambda E,m:ck(fa(E,m)+fb(E,m))&255),'sc':(f'(signed char)({a} + {t})',lambda E,m:sg(ck(fa(E,m)+fb(E,m)),8)),'us':(f'(unsigned short)({a} - {t})',lambda E,m:ck(fa(E,m)-fb(E,m))&65535),
         '<':(f'{a} < {t}',lambda E,m:int(fa(E,m)<fb(E,m))),'==':(f'{a} == {t}',lambda E,m:int(fa(E,m)==fb(E,m))),'?':(f'{a} > {t} ? {a} : {k}',lambda E,m:fa(E,m) if fa(E,m)>fb(E,m) else k),
         'neg':(f'-{a}',lambda E,m:ck(-fa(E,m))),'~':(f'~{a}',lambda E,m:~fa(E,m)),'/':(f'{a} / {k}',lambda E,m:td(fa(E,m),k)),'%':(f'{a} % {k}',lambda E,m:fa(E,m)-k*td(fa(E,m),k)),
         '>>':(f'{a} >> 1',lambda E,m:fa(E,m)>>1),'u>>':(f'(int)((unsigned){a} >> 28)',lambda E,m:(fa(E,m)&0xffffffff)>>28),'u<':(f'(unsigned){a} < {k}u',lambda E,m:int((fa(E,m)&0xffffffff)<k)),
         'min':(f'{a} < {k} ? {a} : {k}',lambda E,m:min(fa(E,m),k)),'l':(f'(int)((long){a} * {k} - {k})',lambda E,m:ck(fa(E,m)*k-k))}[o]
    p.pv=[]; p.gl=[]
    star=lambda t:f'*{t}' if t[0]!='&' else f'*({t})'
    def glob():
        n=p.nm('g'); p.gl.append(n); p.cl.append(f'owns {n};'); r=p.c() if R.random()<.6 else None
        if r is not None: p.req.append(f'requires {n} == {r};')
        def s(E,m): E['&'+n]=m.new(r); E['old '+n]=m.v[E['&'+n]]
        p.init.append(s); p.olds.append(n); p.ptrs.append(('&'+n,lambda E:E['&'+n],'param')); p.ints.append((n,lambda E,m:(m.see(E['&'+n]),m.v[E['&'+n]])[1]))
    def o_gcall():
        if not p.gl: raise Skip
        n=R.choice(p.gl); r=R.random(); k=p.c()
        if r<.4: f=f'tg{n}{k}'; p.e(f,f'void {f}(void);',f'extern void {f}() {{ owns {n}; ensures {n} == {k}; }}'); new=lambda m,o:k
        elif r<.7: f=f'hg{n}'; p.e(f,f'void {f}(void);',f'extern void {f}() {{ owns {n}; }}'); new=lambda m,o:anyv(m.r)
        else: f=f'inc{n}'; p.e(f,f'void {f}(void);',f'extern void {f}() {{ owns {n}; requires {n} < 1000; ensures {n} == old({n}) + 1; }}'); new=lambda m,o:o+1
        p.body.append(f'{f}();')
        def s(E,m): c=E['&'+n]; m.need(c); m.v[c]=new(m,m.v[c])
        p.sim.append(s)
    def o_pvar():
        t,ev,_=ptr(); v=p.nm('v'); p.body.append(f'int *{v} = {t};')
        def s(E,m): E[v]=ev(E)
        p.sim.append(s); p.pv.append(v); p.ptrs.append((v,lambda E:E[v],'alias'))
    def o_pset():
        if not p.pv: raise Skip
        v=R.choice(p.pv); t,ev,_=ptr(); r=R.random(); G=None
        if r<.35: p.body.append(f'{v} = {t};')
        elif r<.55 and p.ints:
            n,f=R.choice(p.ints); k=R.choice([0,1,2,3,5]); p.body.append(f'if ({n} == {k}) {{ {v} = {t}; }}'); G=lambda E,m:f(E,m)==k
        elif r<.75: w=p.nm('w'); p.body.append(f'int **{w} = &{v}; *{w} = {t};')
        else: p.e('setp','void setp(int **a, int *v);','extern void setp(int **a, int *v) { owns *a; ensures *a == v; }'); p.body.append(f'setp(&{v}, {t});')
        def s(E,m):
            x=ev(E)
            if G is None or G(E,m): E[v]=x
        p.sim.append(s)
    def o_pp():
        if not p.pv: raise Skip
        v=R.choice(p.pv); w=p.nm('w'); p.body.append(f'int **{w} = &{v};'); p.sim.append(lambda E,m:None); p.ptrs.append((f'*{w}',lambda E:E[v],'alias'))
    def o_cond():
        if not p.ints: raise Skip
        a,b=ptr(),ptr(); n,f=R.choice(p.ints); k=R.choice([0,1,2,3,5]); v=p.nm('v'); p.body.append(f'int *{v} = {n} < {k} ? {a[0]} : {b[0]};')
        def s(E,m): E[v]=a[1](E) if f(E,m)<k else b[1](E)
        p.sim.append(s); p.pv.append(v); p.ptrs.append((v,lambda E:E[v],'alias'))
    def o_tab():
        a,b=ptr(),ptr(); v=p.nm('t'); p.body.append(f'int *{v}[2]; {v}[0] = {a[0]}; {v}[1] = {b[0]};')
        def s(E,m): E[v]=[a[1](E),b[1](E)]
        p.sim.append(s); t,f=idx(2); p.ptrs+=[(f'{v}[{t}]',lambda E:E[v][f(E)],'alias'),(f'{v}[1]',lambda E:E[v][1],'alias')]
    def o_shadow():
        c=[n for n,_ in p.ints if re.fullmatch(r'[xg]\d+',n)]
        if not c: raise Skip
        n=R.choice(c); k=p.c(); q=[x for x in p.ptrs if not re.search(r'\b'+n+r'\b',x[0])]
        if not q: raise Skip
        t,ev,_=R.choice(q); p.body.append(f'{{ int {n} = {k}; {star(t)} = {n}; }}')
        def s(E,m): c=ev(E); m.need(c); m.v[c]=k
        p.sim.append(s)
    def o_seth():
        t,ev,_=ptr(); v=p.nm('h'); p.e('seth','void seth(struct h *a, int *v);','extern void seth(struct h *a, int *v) { owns *a; ensures a->p == v; ensures a->t == old(a->t); }')
        p.body.append(f'struct h {v}; {v}.p = {t}; {v}.t = 1;'); t2,ev2,_=ptr(); two=R.random()<.7
        if two: p.body.append(f'seth(&{v}, {t2});')
        def s(E,m): E[v]=ev2(E) if two else ev(E)
        p.sim.append(s); p.ptrs.append((v+'.p',lambda E:E[v],'alias'))
    def o_swap():
        a,b=ptr(),ptr()
        if a[0]==b[0]: raise Skip
        p.e('swp','void swp(int *a, int *b) { int t = *a; *a = *b; *b = t; }','void swp(int *a, int *b) { owns *a; owns *b; ensures *a == old(*b); ensures *b == old(*a); }'); p.body.append(f'swp({a[0]}, {b[0]});')
        def s(E,m):
            x,y=a[1](E),b[1](E); m.need(x); m.need(y)
            if x==y: raise Undef
            m.v[x],m.v[y]=m.v[y],m.v[x]
        p.sim.append(s)
    def o_iset():
        t,ev,_=ptr(); k=p.c(); f=R.choice(['iset','iadd','iset2'])
        p.e(f,{'iset':'static void iset(int *p, int v) { *p = v; }','iadd':'static void iadd(int *p, int v) { int t = *p; if (t < 1000) { *p = v; } else { *p = v; } }','iset2':'static void iset1(int *q, int v) { *q = v; }\nstatic void iset2(int *p, int v) { iset1(p, v + 1); iset1(p, v); }'}[f],'')
        p.body.append(f'{f}({t}, {k});')
        def s(E,m): c=ev(E); m.need(c); m.v[c]=k
        p.sim.append(s)
    def o_iget():
        t,ev,_=ptr(); v=p.nm('y'); p.e('iget','static int iget(int *p) { return *p; }',''); p.body.append(f'int {v} = iget({t});')
        def s(E,m): c=ev(E); m.see(c); E[v]=m.v[c]
        p.sim.append(s); p.ints.append((v,lambda E,m:E[v]))
    def o_iid():
        t,ev,_=ptr(); v=p.nm('v'); p.e('iid','static int *iid(int *p) { return p; }',''); p.body.append(f'int *{v} = iid({t});')
        def s(E,m): E[v]=ev(E)
        p.sim.append(s); p.pv.append(v); p.ptrs.append((v,lambda E:E[v],'alias'))
    def o_dang():
        if R.random()<.7: raise Skip
        v=p.nm('v'); k=R.randrange(3); p.e('dl','static int *dl0(void) { int v = 3; return &v; }\nstatic int *dl1(void) { return dl0(); }\nint *GD; static void dlg(void) { int v = 3; GD = &v; }' if 0 else 'static int *dl0(void) { int v = 3; return &v; }\nstatic int *dl1(void) { return dl0(); }','')
        p.body.append(f'int *{v} = dl{k&1}();')
        def s(E,m): E[v]=('dead',v)
        p.sim.append(s); p.ptrs+=[(v,lambda E:E[v],'alias')]*3
    def o_arith():
        t,f=expr(); v=p.nm('y'); p.body.append(f'int {v} = {t};')
        def s(E,m): E[v]=f(E,m)
        p.sim.append(s); p.ints+=[(v,lambda E,m:E[v])]*2
    def o_if():
        if not p.ints: raise Skip
        n,f=R.choice(p.ints); k=R.choice([0,1,2,3,5]); c=R.choice(['==','<','>=','!=']); t,ev,_=ptr(); k2=p.c(); d=t if t[0]!='&' else f'({t})'
        g={'==':lambda a:a==k,'<':lambda a:a<k,'>=':lambda a:a>=k,'!=':lambda a:a!=k}[c]
        p.body.append(f'if ({n} {c} {k}) {{ *{d} = {k2}; }}')
        def s(E,m):
            if g(f(E,m)): x=ev(E); m.need(x); m.v[x]=k2
        p.sim.append(s)
    def o_take():
        t,ev,kd=ptr()
        k=p.c() if R.random()<.6 else None; n='take'+(str(k) if k is not None else '')
        p.e(n,f'void {n}(int *a);',f'extern void {n}(int *a) {{ consumes *a;{f" ensures *a == {k};" if k is not None else ""} }}'); p.body.append(f'{n}({t});')
        def s(E,m): c=ev(E); m.need(c); m.own.discard(c); m.free.append(c)
        p.sim.append(s); p.taken.append((t,ev))
    def giveback(t,ev,k2):
        g='give'+(str(k2) if k2 is not None else '')
        p.e(g,f'void {g}(int *a);',f'extern void {g}(int *a) {{ produces *a;{f" ensures *a == {k2};" if k2 is not None else ""} }}'); p.body.append(f'{g}({t});')
        def s2(E,m):
            c=ev(E)
            if c in m.own: raise Undef
            m.own.add(c); m.v[c]=anyv(m.r) if k2 is None else k2
        p.sim.append(s2)
    def o_give():
        if not p.taken: raise Skip
        t,ev=p.taken.pop(R.randrange(len(p.taken))); giveback(t,ev,p.c() if R.random()<.3 else None)
    def o_re():
        t,ev,kd=ptr()
        if kd!='heap': raise Skip
        v=p.nm('z'); keep=R.random()<.6; n='rek' if keep else 're'
        p.e(n,f'int *{n}(int *a);',f'extern int *{n}(int *a) {{ consumes allocation(a, 4); consumes *a; allocates(result, 4); produces *result;{" ensures *result == old(*a);" if keep else ""} }}')
        p.body.append(f'int *{v} = {n}({t});')
        def s(E,m):
            c=ev(E); m.need(c)
            if 'tok '+t not in E: raise Undef
            o=m.v[c]; m.own.discard(c); m.free.append(c); E[v]=m.any(o if keep else None); E['tok '+v]=1; del E['tok '+t]
        p.sim.append(s); p.ptrs[:]=[q for q in p.ptrs if q[0]!=t]; p.ptrs.append((v,lambda E:E[v],'heap'))
    def o_cb():
        t,ev,_=ptr(); k=p.c(); n=f'C{k}'; g=f'cb{k}'
        if (f'void (*{g})(int *a)',f'void (*{g})(int32*)') not in p.par:
            p.par.append((f'void (*{g})(int *a)',f'void (*{g})(int32*)')); p.req.append(f'requires {n}({g});'); p.ext[n]=('',f'contract void {n}(int32* a) {{ owns *a; ensures *a == {k}; }}')
        p.body.append(f'{g}({t});')
        def s(E,m): c=ev(E); m.need(c); m.v[c]=k
        p.sim.append(s)
    def o_loop():
        if p.loop: raise Skip
        t,ev,_=ptr(); N=R.choice([1,2,3]); r=R.random(); d=t if t[0]!='&' else f'({t})'
        if r<.4: k=p.c(); b=f'*{d} = {k};'; f=lambda m:k
        else:
            k=p.c() if R.random()<.5 else None; n='touch'+(str(k) if k is not None else '')
            p.e(n,f'void {n}(int *a);',f'extern void {n}(int *a) {{ owns *a;{f" ensures *a == {k};" if k is not None else ""} }}'); b=f'{n}({t});'; f=lambda m:anyv(m.r) if k is None else k
        p.loop=N; p.body.append(f'int i = 0; while (i < {N}) {{ {b} i = i + 1; }}')
        def s(E,m):
            for _ in range(N): c=ev(E); m.need(c); m.v[c]=f(m)
        p.sim.append(s)
    def vparam():
        a,b=p.nm('v'),p.nm('v'); sep=R.random()<.5
        for n in(a,b): p.par.append((f'int *{n}',f'int *{n}')); p.cl.append(f'views *{n};')
        if sep: p.req.append(f'requires separate(memory({a}[0..1]), memory({b}[0..1]));')
        def s(E,m):
            c=m.new(); m.own.discard(c); m.rd.add(c); E[a]=c
            if sep or m.r.random()<.5: c=m.new(); m.own.discard(c); m.rd.add(c)
            E[b]=c
            for n in(a,b): E['old *'+n]=m.v[E[n]]
        p.init.append(s)
        for n in(a,b): p.ptrs.append((n,lambda E,n=n:E[n],'view')); p.olds.append('*'+n)
    def o_h():
        t,ev,_=ptr(); v=p.nm('h'); w=R.random()<.6
        p.e('mkh','struct h mkh(int *p) { struct h h; h.p = p; h.t = 1; return h; }','struct h mkh(int *p) { ensures result.p == p; }')
        if w: p.body.append(f'struct h {v} = mkh({t});')
        else: p.body.append(f'struct h {v}; {v}.p = {t}; {v}.t = {p.c()};')
        def s(E,m): E[v]=ev(E)
        p.sim.append(s); p.ptrs.append((v+'.p',lambda E:E[v],'alias'))
        if R.random()<.3:
            v2=p.nm('h'); p.body.append(f'struct h {v2} = {v};'); p.ptrs.append((v2+'.p',lambda E:E[v],'alias'))
    def o_id():
        t,ev,_=ptr(); v=p.nm('i'); r=R.random()
        if r<.5:
            p.e('idp','int *idp(int *p);','extern int *idp(int *p) { ensures result == p; }'); p.body.append(f'int *{v} = idp({t});'); f=lambda E,m:ev(E)
        else:
            u,eu,_=ptr(); p.e('pick','int *pick(int *p, int *q);','extern int *pick(int *p, int *q) { ensures result == p or result == q; }'); p.body.append(f'int *{v} = pick({t}, {u});'); f=lambda E,m:m.r.choice([ev,eu])(E)
        def s(E,m): E[v]=f(E,m)
        p.sim.append(s); p.ptrs.append((v,lambda E:E[v],'alias'))
    def o_box():
        t,ev,_=ptr(); v=p.nm('d'); k=p.c() if R.random()<.5 else None; tok=R.random()<.6; n='mkb'+('a' if tok else '')+(str(k) if k is not None else '')
        p.e(n,f'struct bx *{n}(int *p);',f'extern struct bx *{n}(int *p) {{ {"allocates(result, 16); " if tok else ""}produces *result; ensures aligned(result, 8); ensures result->p == p;{f" ensures result->v == {k};" if k is not None else ""} }}')
        p.e('dropb','void dropb(struct bx *p);','extern void dropb(struct bx *p) { consumes *p; }'); p.e('freeb','void freeb(struct bx *p);','extern void freeb(struct bx *p) { consumes allocation(p, 16); consumes *p; }')
        p.body.append(f'struct bx *{v} = {n}({t});')
        def s(E,m): E[v]=ev(E); E[v+'v']=m.new(k)
        p.sim.append(s); p.ptrs.append((v+'->p',lambda E:E[v],'alias')); p.ptrs.append((f'&{v}->v',lambda E:E[v+'v'],'box')); p.ints.append((v+'->v',lambda E,m:m.v[E[v+'v']]))
        p.end.append(f'{"freeb" if tok else "dropb"}({v});')
    def o_ucopy():
        if not p.us: raise Skip
        a,b=R.sample(p.us,2); p.body.append(f'*{a} = *{b};')
        def s(E,m):
            for x in '.i','.t': m.need(E[a+x]); m.need(E[b+x]); m.v[E[a+x]]=m.v[E[b+x]]
        p.sim.append(s)
    def o_read():
        t,ev,_=ptr(); v=p.nm('r'); L=R.random()<.3
        if L: p.e('look','int look(int *a);','extern int look(int *a) { views *a; ensures result == *a; }')
        p.body.append(f'int {v} = look({t});' if L else f'int {v} = *{t if t[0]!="&" else "("+t+")"};')
        def s(E,m): c=ev(E); m.see(c); E[v]=m.v[c]
        p.sim.append(s); p.ints.append((v,lambda E,m:E[v]))
    def o_storeint():
        if not p.ints: raise Skip
        t,ev,_=ptr(); n,iv=R.choice(p.ints); p.body.append(f'*{t if t[0]!="&" else "("+t+")"} = {n};')
        def s(E,m):
            c=ev(E); m.need(c); m.v[c]=iv(E,m)
        p.sim.append(s)
    p.units=[]
    def unit(f,name=None):
        b,q=len(p.body),len(p.sim); f(); p.units.append(((name or f.__name__).replace('o_',''),p.body[b:],p.sim[q:]))
    def op():
        o=[(a,(float(W.get('ucopy',6)) if a is o_ucopy and p.us and 'ucopy' not in NO else w)) for a,w in ops]; f=R.choices([a for a,_ in o],[w for _,w in o])[0]; unit(f)
    if R.random()<AR:
        if R.random()<.6: parr()
        if R.random()<.5 or not p.arr: unit(larr)
        N0=min(N for _,N in p.arr); [newix(N0) for _ in range(R.choice([0,1,1,2]))]
        for _ in range(R.choice([1,2,3])): elem()
    if R.random()<.7: unit(local)
    if R.random()<.35: param()
    if R.random()<float(os.environ.get("UP",".12")): uparams()
    if R.random()<.4: glob()
    if R.random()<.15: vparam()
    if R.random()<.25: unit(local)
    ops=[(o_mk,3),(o_store,4),(o_setx,1),(o_touch,3),(o_cp,2),(o_take,2),(o_give,4),(o_re,1.5),(o_cb,1.5),(o_loop,1),(o_el,3 if p.arr else 0),(o_fill,1.5 if p.arr else 0),(o_arith,3),(o_if,1.5),(o_gcall,3 if p.gl else 0),(o_iset,3),(o_iget,2),(o_iid,1.5),(o_dang,1),(o_pvar,2),(o_pset,3 if p.pv else 0),(o_pp,1.5 if p.pv else 0),(o_cond,1.5),(o_tab,1),(o_shadow,1),(o_seth,1.5),(o_swap,1.5),(o_h,2),(o_id,2),(o_box,2),(o_ucopy,3 if 0 else 0),(o_read,2),(o_storeint,1)]
    NO=os.environ.get('NO','').split(',')
    W=dict(x.split(':') for x in os.environ.get('W','').split(',') if x); ops=[(a,float(W.get(a.__name__[2:],w))) for a,w in ops]
    ops=[(a,0 if a.__name__[2:] in NO else w) for a,w in ops]
    for _ in range(R.choice([2,3,3,4,5,6]+([6,7,8] if os.environ.get('LONG') else []))):
        try: op()
        except Skip: pass
    # result
    c=[(f'*{t}' if t[0]!='&' else f'*({t})',lambda E,m,ev=ev:(m.see(ev(E)),m.v[ev(E)])[1]) for t,ev,_ in p.ptrs]+p.ints*2
    if not c: raise Skip
    t,rev=R.choice(c); p.body.append(f'int res = {t};')
    def s(E,m): E['res']=rev(E,m)
    p.sim.append(s); p.units.append(('res',p.body[-1:],p.sim[-1:]))
    for t,ev in p.taken: unit(lambda t=t,ev=ev:giveback(t,ev,None),'give')
    for t,ev,kd in p.ptrs:
        if kd=='heap': p.e('fi','void fi(int *a);','extern void fi(int *a) { consumes allocation(a, 4); consumes *a; }'); p.end.append(f'fi({t});')
        if kd=='loose': p.e('drop','void drop(int *a);','extern void drop(int *a) { consumes *a; }'); p.end.append(f'drop({t});')
    return p
def runs(p,n):
    res=[]; ud=0
    for i in range(n):
        m=Mem(random.Random(R.random())); E={}
        try:
            for s in p.init+[x for u in p.units for x in u[2]]: s(E,m)
            res.append((E['res'],{o:E['old '+o] for o in p.olds}))
        except (Undef,KeyError): ud+=1
    return res,ud
def ends(p):
    b=' '.join(x for u in p.units for x in u[1])
    return [e for e in p.end if re.search(r'\*'+re.search(r'\((\w+)\)',e)[1]+r'\b = ',b) and not re.search(r'\bre(k)?\('+re.search(r'\((\w+)\)',e)[1]+r'\)',b)]
def claimbad(p,c,n=80):
    res,ud=runs(p,n)
    if ud or not res: return None
    q=re.match(r'result (<=|>=|==) (-?\d+)$',c)
    if q: k=int(q[2]); g={'<=':lambda r:r<=k,'>=':lambda r:r>=k,'==':lambda r:r==k}[q[1]]; return [r for r,d in res if not g(r)]
    if c.startswith('result == old('): o=c[14:-1]; return [r for r,d in res if r!=d[o]]
def shrink(p,c):
    ch=True
    while ch:
        ch=False
        for i in range(len(p.units)-1,-1,-1):
            if p.units[i][0]=='res': continue
            old=p.units; p.units=old[:i]+old[i+1:]
            if claimbad(p,c) and verify(*render(p,c))[0]==0: ch=True
            else: p.units=old
    return '+'.join(u[0] for u in p.units)
def render(p,ens):
    c=TYPES+''.join(f'int {g};\n' for g in p.gl)+''.join(x[0]+'\n' for x in p.ext.values())
    c+=f'int f({", ".join(x[0] for x in p.par) or "void"}) {{\n'+''.join(f'    {b}\n' for b in [x for u in p.units for x in u[1]]+ends(p))+'    return res;\n}\n'
    k='verifying "f.c";\n'+''.join(x[1]+'\n' for x in p.ext.values())+f'int f({", ".join(x[1] for x in p.par)}) {{\n'+''.join(f'    {b}\n' for b in p.cl+p.req)+f'    ensures {ens};\n}}'+(f' by {{\n    step_until(loop(0).entry);\n    loop {{\n        decreases {p.loop} - i;\n        invariant 0 <= i and i <= {p.loop};\n    }}\n}}' if any(u[0]=='loop' for u in p.units) else '')+'\n'
    return c,k
def is203(p,c):
    a,b=render(p,c); r=re.sub(r'\{ int ([xg]\d+) = (-?\d+); (.*?) = \1; \}',r'{ int zz\1 = \2; \3 = zz\1; }',a)
    return r!=a and verify(r,b)[0]!=0
def verify(c,k):
    open(f'{D}/f.c','w').write(c); open(f'{D}/f.click','w').write(k)
    try: q=subprocess.run([CL,'verify',f'{D}/f.click'],capture_output=True,text=True,timeout=60)
    except subprocess.TimeoutExpired: return -9,'timeout'
    return q.returncode,q.stdout+q.stderr
if __name__=='__main__':
  st=collections.Counter(); seen=collections.Counter(); t0=last=time.time(); n=0
  while time.time()-t0<SECS:
    try: p=gen()
    except Skip: continue
    res,ud=runs(p,60)
    if ud==60 and R.random()<.5:
        rc,o=verify(*render(p,'0 == 0')); st['U ACCEPT' if rc==0 else 'U refused']+=1
        if rc==0 and p.gl and 'take' in render(p,'0 == 0')[0]: st['#147']+=1; continue
        if rc==0: print('UBHIT',SEED,n); print('\n'.join(l for l in ''.join(render(p,'0 == 0')).splitlines() if l not in TYPES.splitlines()),flush=True)
        continue
    if ud or not res: st['undefined']+=1; continue
    n+=1; rc,o=verify(*render(p,'0 == 0'))
    if 'panicked at' in o: st['PANIC']+=1; open(f'{D}/panic{n}.txt','w').write('\n'.join(render(p,'0 == 0'))+o[:1500])
    if rc:
        key='base PANIC' if 'panicked at' in o else 'base '+next((l for l in o.splitlines() if l.strip()),'')[:30]; st[key]+=1; seen[key]+=1
        if seen[key]<=12: open(f'{D}/{re.sub(chr(92)+"W+","_",key)}{n}.txt','w').write('\n'.join(render(p,'0 == 0'))+o[:1500])
        continue
    st['base ok']+=1
    cl=[(f'result == {k}',[r for r,_ in res if r!=k]) for k in sorted(p.k|{0})]+[(f'result == old({o})',[r for r,d in res if r!=d[o]]) for o in p.olds]
    rs=sorted(r for r,_ in res); cl=[x for x in cl if x[0].startswith('result == old') or not x[1]]+[(f'result == {k}',[r for r in rs if r!=k]) for k in sorted({rs[0],rs[-1],R.choice(rs),R.choice(sorted(p.k|{0}))})]
    if rs[0]<rs[-1]: cl+=[(f'result <= {rs[-1]-1}',[rs[-1]]),(f'result >= {rs[0]+1}',[rs[0]])]
    R.shuffle(cl); cl=cl[:7]; hit=0
    # Only a program whose exact value is proved tests anything: its false claims have no other excuse.
    ex=[f'result == {rs[0]}'] if rs[0]==rs[-1] else [f'result == old({o})' for o in p.olds if all(r==d[o] for r,d in res)][:1]
    strong=bool(ex) and verify(*render(p,ex[0]))[0]==0
    st['value proved' if strong else 'value not proved' if ex else 'value open']+=1
    for c,bad in cl:
        if not bad: 
            rc,o=verify(*render(p,c)); st['T accept' if rc==0 else 'T refused']+=1
            if rc: 
                seen['T']+=1
                if seen['T']<=15: open(f'{D}/true_refused{n}.txt','w').write('\n'.join(render(p,c))+o[:1200])
            continue
        rc,o=verify(*render(p,c)); st['F ACCEPT' if rc==0 else 'F refused']+=1
        if strong: st['false on proved']+=1
        if rc==0 and is203(p,c): st['#203']+=1; continue
        if rc==0 and not hit: hit=1; st['HIT']+=1; sig=shrink(p,c); st['sig '+sig]+=1; a,b=render(p,c); print('HIT',SEED,n,c,sig,'but also',sorted(set(claimbad(p,c) or bad))[:6]); print('\n'.join(l for l in (a+b).splitlines() if l not in TYPES.splitlines()),flush=True)
    if time.time()-last>60: last=time.time(); print(n,dict(st),flush=True)
  print(SEED,n,dict(st))
