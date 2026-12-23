# Two-function fuzzer: f calls g. A claim about f is judged with g replaced by any behaviour its contract allows.
import random,subprocess,sys,time,os,collections,re
CL,SEED,SECS=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
R=random.Random(SEED); D=f'hrun{SEED}'; os.makedirs(D,exist_ok=True)
DEC='struct T { int c; int d; };\nstruct S { int a; int b[2]; struct T n; int *q; };\nint G0;\nint G1;\n'
F=['a','b[0]','b[1]','n.c','n.d']            # int leaves of S
class Skip(Exception): pass
# memory: dict cell->value ; an int pointer value is a cell id; struct at base B has cells (B,leaf) and (B,'q')
def ilv(ps):   # int lvalues readable through params
    o=[]
    for n,k in ps:
        if k=='p': o.append(f'*{n}')
        elif k=='s': o+= [f'{n}->{l}' for l in F]+[f'*{n}->q']
        elif k=='l': o.append(n)
    return o
def addr(lv,env,mem):
    if lv in('G0','G1'): return lv
    if lv.startswith('*') and '->' in lv: return mem[(env[lv[1:].split('->')[0]],'q')]
    if lv.startswith('*'): return env[lv[1:]]
    if '->' in lv: b,l=lv.split('->'); return (env[b],l)
    return ('loc',lv)
def clauses(ps,full):
    """list of (own, text, [lvalues], coversq)"""
    out=[]
    for n,k in ps:
        if k=='p':
            if R.random()<.93: out.append((R.random()<.65,f'{n}[0..1]',[f'*{n}'],None))
        elif k=='s':
            r=R.random(); own=R.random()<.65
            if r<(.75 if full else .4):
                out.append((own,f'*{n}',[f'{n}->{l}' for l in F],n))
                if R.random()<.6: out.append((R.random()<.7,f'{n}->q[0..1]',[f'*{n}->q'],None))
            else:
                for t,ls,q in R.sample([(f'{n}->a',['a'],0),(f'{n}->b[0..2]',['b[0]','b[1]'],0),(f'{n}->b[1]',['b[1]'],0),(f'{n}->n.d',['n.d'],0),(f'{n}->n',None,0),(f'{n}->q',[],1)],R.randint(1,3)):
                    if ls is None: continue
                    out.append((R.random()<.65,t,[f'{n}->{l}' for l in ls],n if q else None))
    for g in('G0','G1'):
        if R.random()<(.6 if full else .35): out.append((R.random()<.65,g,[g],None))
    # drop overlapping b clauses
    seen=set(); res=[]
    for c in out:
        if any(l in seen for l in c[2]): continue
        seen|=set(c[2]); res.append(c)
    return res
def cover(cl):
    rd,wr=set(),set()
    for own,_,ls,q in cl:
        rd|=set(ls)
        if own: wr|=set(ls)
    return rd,wr
def qread(cl): return {q for _,_,_,q in cl if q}
def footprint(cl,env,mem):
    fp=[]
    for own,t,ls,q in cl:
        for l in ls: fp.append((own,addr(l,env,mem)))
        if q: fp.append((own,(env[q],'q')))
    return fp
def disjoint(fp):
    d={}
    for own,a in fp:
        if a in d and (own or d[a]): return False
        d[a]=d.get(a,False) or own
    return True
def usable(cl): # clause reading s->q needs q covered
    q=qread(cl); return all(not(t.endswith('->q[0..1]')) or t.split('->')[0] in q for _,t,_,_ in cl)
def ev(x,env,mem,pre,preenv,res):
    k=x[0]
    if k=='k': return x[1]
    if k=='res': return res
    if k=='cur': return mem[addr(x[1],env,mem)]
    if k=='old': return pre[addr(x[1],env,pre)]
    if k=='plus': return ev(x[1],env,mem,pre,preenv,res)+x[2]
    if k=='arg': return env[x[1]]
def tx(x):
    k=x[0]
    return {'k':lambda:str(x[1]),'res':lambda:'result','cur':lambda:x[1],'old':lambda:f'old({x[1]})','arg':lambda:x[1],'plus':lambda:f'{tx(x[1])} + {x[2]}'}[k]()
OPS={'==':lambda a,b:a==b,'!=':lambda a,b:a!=b,'<=':lambda a,b:a<=b,'>=':lambda a,b:a>=b,'<':lambda a,b:a<b}
def term(rd,ints,res,old=True):
    r=R.random()
    if res and r<.3: return ('res',)
    if ints and r<.4: return ('arg',R.choice(ints))
    if r<.5 or not rd: return ('k',R.choice([0,1,2,3,7]))
    return (('old' if old and R.random()<.5 else 'cur'),R.choice(sorted(rd)))
def claim(rd,ints,res):
    a=term(rd,ints,res)
    for _ in range(9):
        if a[0]!='k': break
        a=term(rd,ints,res)
    if a[0]=='k': raise Skip
    b=term(rd,ints,res)
    if a==b: b=('k',R.choice([0,1,2,7]))
    if a[0]=='cur' and R.random()<.35: b=('old',a[1])
    return (a,R.choice(['==','==','==','==','<=','!=','>=']),b)
def ct(c): return f'{tx(c[0])} {c[1]} {tx(c[2])}'
def hold(c,*a): return OPS[c[1]](ev(c[0],*a),ev(c[2],*a))
def rhs(rd,ints):
    r=R.random()
    if r<.45 or not rd: return ('k',R.choice([0,1,2,3,7]))
    if ints and r<.55: return ('arg',R.choice(ints))
    return ('cur',R.choice(sorted(rd)))
def run_simple(st,env,mem):
    for l,x in st: mem[addr(l,env,mem)]=ev(x,env,mem,mem,env,None)
def mkcallee():
    ps=[]
    for n in ['u','v'][:R.choice([1,1,2])]: ps.append((n,R.choice('pps')))
    if R.random()<.3: ps.append(('k','i'))
    cl=clauses(ps,False)
    if not usable(cl) or not cl: raise Skip
    rd,wr=cover(cl); q=qread(cl)
    rd={l for l in rd}; ints=[n for n,k in ps if k=='i']
    st=[(R.choice(sorted(wr)),rhs(rd,ints)) for _ in range(R.choice([0,1,1,2,3]))] if wr else []
    ptrs=[(n,n) for n,k in ps if k=='p']+[(f'&{n}->{l}',(n,l)) for n,k in ps if k=='s' for l in F if f'{n}->{l}' in rd]+[(f'{n}->q',(n,'Q')) for n in q]
    rp=R.choice(ptrs) if ptrs and R.random()<.2 else None
    ret=None if rp else rhs(rd,ints)
    return dict(ps=ps,cl=cl,rd=rd,wr=wr,st=st,ret=ret,rp=rp,ints=ints)
def newmem():
    m={}; cells=['G0','G1','P0','P1','P2',('loc','x'),('loc','y')]
    for c in cells: m[c]=R.choice([0,1,2,3,7,R.randint(-50,50)])
    for b in ('B0','B1','LV'):
        for l in F: m[(b,l)]=R.choice([0,1,2,3,7,R.randint(-50,50)])
    for b in ('B0','B1','LV'): m[(b,'q')]=R.choice(['P0','P1','P2','G0',('B0','a'),('B1','b[1]')])
    return m
def rprm(ps):
    e={}
    for n,k in ps:
        if k=='p': e[n]=R.choice(['P0','P1','P2','P0','P1','G0','G1',('B0','a'),('B0','b[1]'),('B1','n.d')])
        elif k=='s': e[n]=R.choice(['B0','B0','B1'])
        elif k=='i': e[n]=R.choice([0,1,2,3,7])
    return e
def exec_g(g,env,mem):
    run_simple(g['st'],env,mem)
    if g['rp']:
        t,(n,l)=g['rp'] if isinstance(g['rp'][1],tuple) else (g['rp'][0],(g['rp'][1],None))
        return env[n] if l is None else (mem[(env[n],'q')] if l=='Q' else (env[n],l))
    return ev(g['ret'],env,mem,mem,env,None)
def havoc_g(g,env,mem):
    """any result the contract allows"""
    pre=dict(mem)
    if g['req'] and not all(hold(c,env,mem,mem,env,None) for c in g['req']): return None
    act=dict(mem); r0=exec_g(g,env,act)
    for t in range(12):
        m=dict(pre)
        for own,a in footprint(g['cl'],env,pre):
            if own and isinstance(m[a],int): m[a]=R.choice([0,1,2,3,7,R.randint(-60,60),act[a],pre[a]])
        res=r0 if g['rp'] else R.choice([0,1,2,3,7,R.randint(-60,60),r0])
        # repair equalities
        for c in g['ens']:
            if c[1]=='==' and not hold(c,env,m,pre,env,res):
                x,y=c[0],c[2]
                if x[0]=='cur': m[addr(x[1],env,m)]=ev(y,env,m,pre,env,res)
                elif x[0]=='res' and not g['rp']: res=ev(y,env,m,pre,env,res)
        w={a for own,a in footprint(g['cl'],env,pre) if own}
        if all(m[a]==pre[a] for a in m if a not in w) and all(hold(c,env,m,pre,env,res) for c in g['ens']): mem.clear(); mem.update(m); return (res,)
    mem.clear(); mem.update(act); return (r0,)
def build():
    g=mkcallee()
    # callee contract: true facts only
    g['req']=[]; cand=[]
    if R.random()<.25:
        c=(('cur',R.choice(sorted(g['rd']))) if g['rd'] else ('k',0),'==',('k',R.choice([0,1,2])))
        if c[0][0]=='cur': g['req']=[c]
    if g['req'] and g['st']==[] and False: raise Skip
    for l,x in g['st'][-2:]: cand.append((('cur',l),'==',('old',x[1]) if x[0]=='cur' else x))
    if g['ret']: cand.append((('res',),'==',g['ret']))
    cand+=[(('cur',l),'==',('old',l)) for l in sorted(g['wr'])[:3]]
    cand+=[claim(g['rd'],g['ints'],bool(g['ret'])) for _ in range(3)]
    good=[]; tot=0; alive=list(dict.fromkeys(cand))
    for _ in range(400):
        m=newmem(); e=rprm(g['ps'])
        for c in g['req']: m[addr(c[0][1],e,m)]=c[2][1]
        if not disjoint(footprint(g['cl'],e,m)) or not all(hold(c,e,m,m,e,None) for c in g['req']): continue
        pre=dict(m); r=exec_g(g,e,m); tot+=1
        alive=[c for c in alive if hold(c,e,m,pre,e,r)]
        if tot>60: break
    if tot<10: raise Skip
    g['ens']=R.sample(alive,min(len(alive),R.choice([0,1,1,2,3])))
    # caller
    ps=[(n,k) for n,k in [('p','p'),('q','p'),('s','s')] if R.random()<.7] or [('p','p')]
    if R.random()<.3: ps.append(('k2','i'))
    cl=clauses(ps,True)
    if not usable(cl): raise Skip
    rd,wr=cover(cl); q=qread(cl); locs=['x','y'][:R.choice([0,1,2,2])]
    lv=R.random()<.25   # local struct v
    rd2=set(rd)|set(locs); wr2=set(wr)|set(locs)
    ints=[n for n,k in ps if k=='i']
    stm=[('as',l,('k',R.choice([0,1,2,3,7]))) for l in locs]
    if lv: stm.append(('lv',{l:R.choice([0,1,2,7]) for l in F},R.choice([t for t in ['&x' if 'x' in locs else None,'&G0' ,'p' if ('p','p') in ps else None] if t])))
    ip=[(f'&{l}' if not l.startswith('*') else l[1:],l) for l in sorted(rd2)]
    if lv: ip+=[(f'&v.{l}','V'+l) for l in F]
    sp=[n for n,k in ps if k=='s']+(['&v'] if lv else [])
    def call(into):
        a=[]
        for n,k in g['ps']:
            if k=='p':
                if not ip: raise Skip
                a.append(R.choice(ip))
            elif k=='s':
                if not sp: raise Skip
                a.append(R.choice(sp))
            else: a.append(rhs(set(),ints))
        return ('call',a,into)
    rets=[]
    def asg():
        if wr2: stm.append(('as',R.choice(sorted(wr2)),rhs(rd2,ints)))
    for _ in range(R.choice([0,0,1,2])): asg()
    stm.append(call('r1' if not g['rp'] else 'h1')); rets.append('r1' if not g['rp'] else 'h1')
    for _ in range(R.choice([0,0,1])): asg()
    if g['rp'] and R.random()<.5: stm.append(('hs','h1',R.choice([0,1,5,7])))
    if R.random()<.35:
        stm.append(call('r2' if not g['rp'] else 'h2')); rets.append('r2' if not g['rp'] else 'h2')
    for _ in range(R.choice([0,0,1])): asg()
    fret=R.choice([('v',l) for l in sorted(rd2)]+[('v',x) for x in rets if x[0]=='r']*3+[('hv',x) for x in rets if x[0]=='h']*3+([('v2',l) for l in F] if lv else [])or[('k',0)])
    f=dict(ps=ps,cl=cl,rd=rd,ints=ints,stm=stm,ret=fret,req=[])
    if rd and R.random()<.3: f['req']=[(('cur',R.choice(sorted(rd))),'==',('k',R.choice([0,1,2])))]
    for c in g['req']: pass
    return g,f
def A(l,env,mem):
    if l.startswith('V'): return ('LV',l[1:])
    return addr(l,env,mem)
def exec_f(g,f,env,mem,mode):
    """None if undefined for this state (callee requirement or permission not met)"""
    loc={}; writable={a for own,a in footprint(f['cl'],env,mem) if own}|{('loc','x'),('loc','y')}|{('LV',l) for l in F+['q']}
    readable={a for _,a in footprint(f['cl'],env,mem)}|writable
    val=lambda x:ev(x,env,mem,mem,env,None)
    for s in f['stm']:
        if s[0]=='as':
            v=val(s[2]); a=addr(s[1],env,mem); mem[a]=v
        elif s[0]=='lv':
            for l,v in s[1].items(): mem[('LV',l)]=v
            mem[('LV','q')]={'&x':('loc','x'),'&G0':'G0','p':env.get('p')}[s[2]]
        elif s[0]=='hs':
            a=loc[s[1]]
            if a not in writable: return None
            mem[a]=s[2]
        else:
            e={}
            for (n,k),a in zip(g['ps'],s[1]):
                if k=='p': e[n]=A(a[1],env,mem)
                elif k=='s': e[n]='LV' if a=='&v' else env[a]
                else: e[n]=val(a)
            fp=footprint(g['cl'],e,mem)
            if not disjoint(fp): return None
            for own,a in fp:
                if a not in readable or (own and a not in writable): return None
            if not all(hold(c,e,mem,mem,e,None) for c in g['req']): return None
            if mode=='real': r=exec_g(g,e,mem)
            else:
                r=havoc_g(g,e,mem)
                if r is None: return None
                r=r[0]
            loc[s[2]]=r
    k=f['ret']
    if k[0]=='k': return (k[1],)
    if k[0]=='v': return (loc[k[1]] if k[1] in loc else mem[addr(k[1],env,mem)],)
    if k[0]=='v2': return (mem[('LV',k[1])],)
    a=loc[k[1]]
    return (mem[a],) if a in readable else None
def trials(g,f,n,mode,claims):
    """returns (runs, undefined, {claim:cex})"""
    ok=bad=0; cex={}
    for _ in range(n):
        m=newmem(); e=rprm(f['ps'])
        for c in f['req']: m[addr(c[0][1],e,m)]=c[2][1]
        if not disjoint(footprint(f['cl'],e,m)) or not all(hold(c,e,m,m,e,None) for c in f['req']): continue
        # the frame of a caller: any alias not excluded by the clauses is allowed
        pre=dict(m); r=exec_f(g,f,e,m,mode)
        if r is None: bad+=1; continue
        ok+=1
        for c in claims:
            if c not in cex and not hold(c,e,m,pre,e,r[0]): cex[c]=(dict(e),r[0],{str(k):v for k,v in pre.items() if m[k]!=v},{str(k):m[k] for k in m if m[k]!=pre[k]})
    return ok,bad,cex
def cparams(ps): return ', '.join({'p':f'int *{n}','s':f'struct S *{n}','i':f'int {n}'}[k] for n,k in ps)
def kparams(ps): return ', '.join({'p':f'int32* {n}','s':f'struct S* {n}','i':f'int32 {n}'}[k] for n,k in ps)
def cst(st): return ''.join(f'    {l} = {tx(x)};\n' for l,x in st)
def render(g,f,cl):
    rt='int *' if g['rp'] else 'int '
    c=DEC+f'{rt}g({cparams(g["ps"])}) {{\n{cst(g["st"])}    return {g["rp"][0] if g["rp"] else tx(g["ret"])};\n}}\n'
    b=''
    for s in f['stm']:
        if s[0]=='as': b+=f'    {"int " if s[1] in("x","y") and f"int {s[1]} =" not in b else ""}{s[1]} = {tx(s[2])};\n'
        elif s[0]=='lv': b+='    struct S v;\n'+''.join(f'    v.{l} = {v};\n' for l,v in s[1].items())+f'    v.q = {s[2]};\n'
        elif s[0]=='hs': b+=f'    *{s[1]} = {s[2]};\n'
        else: b+=f'    {"int *" if s[2][0]=="h" else "int "}{s[2]} = g({", ".join(a if isinstance(a,str) else a[0] if a[0] not in("k","arg") else tx(a) for a in s[1])});\n'
    k=f['ret']; r={'k':'0','v':k[1],'v2':f'v.{k[1]}','hv':f'*{k[1]}'}[k[0]]
    c+=f'int f({cparams(f["ps"])}) {{\n{b}    return {r};\n}}\n'
    def sp(n,ps,rt,cl_,req,ens):
        t=f'{rt} {n}({kparams(ps)}) {{\n'
        for own,x,_,_q in cl_: t+=f'    {"owns" if own else "views"} {x};\n'
        for q in req: t+=f'    requires {ct(q)};\n'
        for q in ens: t+=f'    ensures {ct(q)};\n'
        return t+'}\n'
    ge=list(g['ens'])
    k=sp('g',g['ps'],'int32*' if g['rp'] else 'int32',g['cl'],g['req'],ge)
    if g['rp']: k=k[:-2]+f'    ensures result == {g["rp"][0]};\n}}\n'
    k+=sp('f',f['ps'],'int32',f['cl'],f['req'],[cl])
    return c,'verifying "f.c";\n'+k
st=collections.Counter(); seen=collections.Counter(); t0=time.time(); n=0; last=time.time()
def verify(c,k):
    open(f'{D}/f.c','w').write(c); open(f'{D}/f.click','w').write(k)
    try: p=subprocess.run([CL,'verify',f'{D}/f.click'],capture_output=True,text=True,timeout=60)
    except subprocess.TimeoutExpired: return -9,'timeout'
    return p.returncode,p.stdout+p.stderr
if __name__=='__main__':
  while time.time()-t0<SECS:
    try: g,f=build()
    except (Skip,KeyError,IndexError): st['skip']+=1; continue
    cands=list(dict.fromkeys(claim(f['rd'],f['ints'],True) for _ in range(8) if f['rd'] or True))
    try:
        ok,bad,cex=trials(g,f,150,'havoc',cands)
        ok2,bad2,cex2=trials(g,f,40,'real',cands)
    except KeyError: st['skipk']+=1; continue
    if bad+bad2>0 and ok==0 or ok<10: st['undef']+=1; continue
    false=[c for c in cands if c in cex or c in cex2]; true=[c for c in cands if c not in cex and c not in cex2]
    # first: does a harmless claim verify at all? then spend the false claims on it
    n+=1; c0,k0=render(g,f,(('k',0),'==',('k',0))); rc,o=verify(c0,k0)
    if 'panicked at' in o: st['PANIC']+=1; open(f'{D}/panic{n}.txt','w').write(c0+k0+o[:1500])
    if rc!=0:
        key='base '+next((l for l in o.splitlines() if l.strip()),'')[:34]; st[key]+=1; seen[key]+=1
        if seen[key]<=8: open(f'{D}/{re.sub(chr(92)+"W+","_",key)}{n}.txt','w').write(c0+k0+o[:1500])
        continue
    st['base ok']+=1; st['partly undefined' if bad+bad2 else 'defined']+=1
    for c in false[:4]+true[:1]:
        cc,k=render(g,f,c); rc,o=verify(cc,k); F_=c in false
        st[('F' if F_ else 'T')+(' ACCEPT' if rc==0 else ' refused')]+=1
        if 'panicked at' in o: st['PANIC']+=1; open(f'{D}/panic{n}.txt','w').write(cc+k+o[:1500])
        if rc==0 and F_:
            w='real' if c in cex2 else 'havoc'; print('HIT',SEED,n,w,cex2.get(c) or cex.get(c)); print(cc+k,flush=True)
    if time.time()-last>60: last=time.time(); print(n,dict(st),flush=True)
  print(SEED,n,dict(st))
