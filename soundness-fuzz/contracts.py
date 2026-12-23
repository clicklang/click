# Contract fuzzer: random struct shapes and ownership clauses; claims judged on real bytes (ctypes).
import ctypes as C, random, subprocess, sys, time, os, collections, re
CL, SEED, SECS = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
R = random.Random(SEED); D = f'krun{SEED}'; os.makedirs(D, exist_ok=True)
SC = [('signed char',C.c_int8,8,1),('unsigned char',C.c_uint8,8,0),('short',C.c_int16,16,1),('unsigned short',C.c_uint16,16,0),
      ('int',C.c_int32,32,1),('unsigned int',C.c_uint32,32,0),('long',C.c_int64,64,1),('unsigned long',C.c_uint64,64,0),('_Bool',C.c_bool,1,0)]
CK = {'signed char':'int8','unsigned char':'uint8','short':'int16','unsigned short':'uint16','int':'int32','unsigned int':'uint32','long':'int64','unsigned long':'uint64','_Bool':'bool'}
class Ty: pass
def scalar(nobool=False):
    n,c,b,s = R.choice(SC[:-1] if nobool else SC); t=Ty(); t.k='s'; t.name=n; t.c=c; t.bits=b; t.sg=s; return t
def record(decls, depth, union=False, nobool=False):
    t=Ty(); t.k='r'; t.union=union; t.tag=('U' if union else 'S')+str(len(decls)); decls.append(None); slot=len(decls)-1
    fs=[]; cf=[]
    for i in range(R.randint(2,3)):
        name='fghm'[i]; const=False; r=R.random(); ub=union or nobool
        if False:
            n,c,b,s=R.choice([SC[4],SC[5]]); w=R.randint(1,12); f=Ty(); f.k='s'; f.name=n; f.c=c; f.bits=w; f.sg=s; f.bf=1
            fs.append((name,f,f'{n} {name} : {w};',const)); cf.append((name,c,w)); continue
        if r<.35 and depth: f=record(decls,depth-1,False,ub); d=f'struct {f.tag} {name}'
        elif r<.5 and depth: f=record(decls,0,True,True); d=f'union {f.tag} {name}'
        else: f=scalar(ub); d=f'{f.name} {name}'
        cc=f.c
        
        for n in reversed([] if const or (f.k=='r' and f.union) else [R.randint(1,3) for _ in range(R.choice([0,0,0,1,1,2]))]):
            a=Ty(); a.k='a'; a.n=n; a.e=f; a.c=cc*n; f=a; cc=a.c
            d=re.sub(r'(\b[fghm]\b)(?!.*\b[fghm]\b)',rf'\1[{n}]',d,count=1)
        fs.append((name,f,('const ' if const else '')+d+';',const)); cf.append((name,cc))
    t.fs=fs; t.c=type(t.tag,(C.Union if union else C.Structure,),{'_fields_':cf})
    kw='union' if union else 'struct'; order=len([x for x in decls if x])
    decls[slot]=(order,f'{kw} {t.tag} {{ '+' '.join(x[2] for x in fs)+' };'); return t
def leaves(t,path='',acc=(),const=False):
    if t.k=='s': yield path,acc,t,const; return
    if t.k=='a':
        for i in range(t.n): yield from leaves(t.e,f'{path}[{i}]',acc+(i,),const)
        return
    for n,f,_,c in t.fs: yield from leaves(f,(path+'.' if path else '')+n,acc+(n,),const or c)
def nodes(t,path='',acc=()):
    if path: yield path,acc,t
    if t.k=='a':
        for i in range(t.n): yield from nodes(t.e,f'{path}[{i}]',acc+(i,))
    elif t.k=='r':
        for n,f,_,c in t.fs: yield from nodes(f,(path+'.' if path else '')+n,acc+(n,))
def rng(t,acc):
    off=0
    for a in acc:
        if t.k=='a': off+=a*C.sizeof(t.e.c); t=t.e
        else:
            d=getattr(t.c,a); f=[x for x in t.fs if x[0]==a][0][1]; off+=d.offset
            if getattr(f,'bf',0): return off,off+C.sizeof(f.c),f
            t=f
    return off,off+C.sizeof(t.c),t
def get(o,acc):
    for a in acc: o=o[a] if isinstance(a,int) else getattr(o,a)
    return int(o)
def put(o,acc,v):
    for a in acc[:-1]: o=o[a] if isinstance(a,int) else getattr(o,a)
    a=acc[-1]
    if isinstance(a,int): o[a]=v
    else: setattr(o,a,v)
class Skip(Exception): pass
def cty(t):  # promoted (bits, signed)
    if t is None: return (32,1)
    if isinstance(t,int): return (32,1) if -2**31<=t<2**31 else (64,1)
    if getattr(t,'bf',0) or t.bits<32: return (32,1)
    return (t.bits,t.sg)
def ccmp(f,x,tx,y,ty):
    a,b=cty(tx),cty(ty); w=max(a[0],b[0]); sg=1
    if (a[0]==w and not a[1]) or (b[0]==w and not b[1]): sg=0
    if not sg: x%=1<<w; y%=1<<w
    return f(x,y)
def case():
    decls=[]; T=record(decls,2)
    P=[]; names=['s','t'][:R.choice([1,2,2])]
    for n in names:
        cl=[]; r=R.random(); own=R.random()<.6
        if r<.5: cl.append((own,'*'+n,0,C.sizeof(T.c)))
        else:
            ns=list(nodes(T)); R.shuffle(ns)
            for path,acc,t in [x for x in ns if not(x[2].k=='a' and x[2].e.k=='a')][:R.randint(1,3)]:
                a,b,tt=rng(T,acc)
                if getattr(tt,'bf',0): txt=f'{n}->{path}'
                elif t.k=='a': txt=f'{n}->{path}[0..{t.n}]'
                else: txt=f'{n}->{path}'
                o=R.random()<.6
                if any((o or q[0]) and a<q[3] and q[2]<b for q in cl): continue
                cl.append((o,txt,a,b))
        P.append((n,cl))
    ls=[]
    for n,cl in P:
        for path,acc,t,const in leaves(T):
            a,b,_=rng(T,acc); cov=[q for q in cl if q[2]<=a and b<=q[3]]
            if cov: ls.append((n,path,acc,t,const,any(q[0] for q in cov)))
    if not ls: raise Skip
    def lt(l): return f'{l[0]}->{l[1]}'
    def bound(t): return (0,1) if t.name=='_Bool' else ((-(1<<t.bits-1),(1<<t.bits-1)-1) if t.sg else (0,(1<<t.bits)-1))
    # requires
    req=[]
    for _ in range(R.choice([0,0,1,2])):
        a=R.choice(ls); lo,hi=bound(a[3])
        if R.random()<.6:
            k=max(lo,min(hi,R.choice([0,1,2,3,-1]))); req.append((a,R.choice(['==','<=','>=']),k))
        else: req.append((a,R.choice(['==','<=','!=']),R.choice(ls)))
    st=[]; own=[l for l in ls if l[5] and not l[4]]
    for _ in range(R.choice([0,1,1,2,3])):
        if own: st.append((R.choice(own),R.choice([0,1,3,-1,255,'l'])))
    st=[(l,(R.choice(ls) if v=='l' else v)) for l,v in st]
    ret=R.choice([None]+[l for l in ls if l[3].bits<=32 and l[3].name!='unsigned int'])
    def atom():
        r=R.random()
        if r<.12 and len(names)==2: return ('ptr',)
        l=R.choice(ls); o=R.random()<.4
        return ('res',) if ret is not None and r<.3 else ('old' if o else 'cur',l)
    a=atom()
    if a==('ptr',): ens=('ptr',R.choice(['==','!=']))
    else:
        r=R.random()
        if r<.5:
            b=atom()
            while b==('ptr',): b=atom()
        else:
            lo,hi=bound(a[1][3]) if a[0]!='res' else (-3,3); b=('k',R.choice([0,1,3,-1,255,lo,hi,hi-1,lo+1]))
        ens=('cmp',a,R.choice(['==','==','<=','>=','!=','<']),b)
    def ts(x): return 'result' if x[0]=='res' else str(x[1]) if x[0]=='k' else (f'old({lt(x[1])})' if x[0]=='old' else lt(x[1]))
    et=f's {ens[1]} t' if ens[0]=='ptr' else f'{ts(ens[1])} {ens[2]} {ts(ens[3])}'
    ops={'==':lambda x,y:x==y,'!=':lambda x,y:x!=y,'<=':lambda x,y:x<=y,'>=':lambda x,y:x>=y,'<':lambda x,y:x<y}
    isb=lambda x: x[0] in('cur','old') and x[1][3].name=='_Bool'
    if ens[0]=='cmp' and (isb(ens[1]) or isb(ens[3])):
        if not(isb(ens[1]) and isb(ens[3])): raise Skip
        ens=(ens[0],ens[1],R.choice(['==','!=']),ens[3]); et=f'{ts(ens[1])} {ens[2]} {ts(ens[3])}'
    req=[q for q in req if not(q[0][3].name=='_Bool' or isinstance(q[2],tuple) and q[2][3].name=='_Bool')]
    # search counterexample on real memory
    sz=C.sizeof(T.c); al=C.alignment(T.c); sat=0; cex=None
    allleaves=list(leaves(T))
    for _ in range(300):
        buf=C.create_string_buffer(4*sz+64); base=(-C.addressof(buf))%16
        off={'s':0}
        if len(names)==2: off['t']=R.choice([0,0,sz,al*R.randint(0,sz//al)])
        ok=True; regs=[(q[0],off[n]+q[2],off[n]+q[3],n) for n,cl in P for q in cl]
        for i,x in enumerate(regs):
            for y in regs[i+1:]:
                if (x[0] or y[0]) and x[1]<y[2] and y[1]<x[2]: ok=False
        if not ok: continue
        # a shifted overlap would reinterpret members; keep only same-type overlap
        if len(names)==2 and 0<off['t']<sz: continue
        ob={n:T.c.from_buffer(buf,base+off[n]) for n in names}
        for o in ob.values():
            for path,acc,t,_c in allleaves:
                put(o,acc,R.choice([0,1]) if t.name=='_Bool' else R.choice([0,1,2,3,-1,127,255,R.getrandbits(63)]))
        for x,op,y in R.sample(req,len(req))+req:
            if op=='==' or (op in('<=','>=') and not isinstance(y,tuple) and R.random()<.7):
                try: put(ob[x[0]],x[2],y if not isinstance(y,tuple) else get(ob[y[0]],y[2]))
                except Exception: pass
        val=lambda l: get(ob[l[0]],l[2])
        if not all(ccmp(ops[op],val(x),x[3],val(y) if isinstance(y,tuple) else y,y[3] if isinstance(y,tuple) else y) for x,op,y in req): continue
        sat+=1; pre={(l[0],l[1]):val(l) for l in ls}
        for l,v in st: put(ob[l[0]],l[2],(val(v) if isinstance(v,tuple) else v))
        res=0 if ret is None else val(ret)
        tyof=lambda x: None if x[0]=='res' else x[1] if x[0]=='k' else x[1][3]
        ev=lambda x: res if x[0]=='res' else x[1] if x[0]=='k' else pre[(x[1][0],x[1][1])] if x[0]=='old' else val(x[1])
        good=ops[ens[1]](off['s'],off['t']) if ens[0]=='ptr' else ccmp(ops[ens[2]],ev(ens[1]),tyof(ens[1]),ev(ens[3]),tyof(ens[3]))
        if not good: cex=(dict(off),{k:v for k,v in pre.items()},res); break
        if sat>60: break
    if not sat: raise Skip
    src='\n'.join(d for _,d in sorted(decls))+'\n'
    par=', '.join(f'struct {T.tag} *{n}' for n in names)
    body=''.join(f'    {lt(l)} = {lt(v) if isinstance(v,tuple) else v};\n' for l,v in st)
    src+=f'int f({par}) {{\n{body}    return {"0" if ret is None else lt(ret)};\n}}\n'
    ck='verifying "f.c";\nint32 f('+', '.join(f'struct {T.tag}* {n}' for n in names)+') {\n'
    for n,cl in P:
        for q in cl: ck+=f'    {"owns" if q[0] else "views"} {q[1]};\n'
    for x,op,y in req: ck+=f'    requires {lt(x)} {op} {lt(y) if isinstance(y,tuple) else y};\n'
    return src,ck+f'    ensures {et};\n}}\n',cex
st=collections.Counter(); seen=collections.Counter(); t0=time.time(); n=0; last=0
while time.time()-t0<SECS:
    try: src,ck,cex=case()
    except Skip: st['skip']+=1; continue
    if cex is None and R.random()<.75: continue
    n+=1; open(f'{D}/f.c','w').write(src); open(f'{D}/f.click','w').write(ck)
    try: p=subprocess.run([CL,'verify',f'{D}/f.click'],capture_output=True,text=True,timeout=60)
    except subprocess.TimeoutExpired: st['timeout']+=1; open(f'{D}/timeout{n}.txt','w').write(src+ck); continue
    out=p.stdout+p.stderr; first=next((l for l in out.splitlines() if l.strip()),'')
    kind='T' if cex is None else 'F'
    m=re.search(r'panicked at (\S+)',out)
    if m: key='PANIC '+m[1]
    elif p.returncode==0: key='ACCEPT'
    else: key=first.strip()[:40]
    if m or first.startswith('internal') or kind+key=='FACCEPT' or 'syntax' in key or (kind=='T' and key!='ACCEPT'):
        k=kind+key; seen[k]+=1
        if seen[k]<=6 or k=='FACCEPT': open(f'{D}/{re.sub(chr(92)+"W+","_",k)[:60]}_{n}.txt','w').write(f'{src}\n{ck}\ncex {cex}\n{out[:1500]}')
    st[kind+':'+key]+=1
    if kind+key=='FACCEPT': print('HIT',SEED,n,cex,flush=True); print(src+ck,flush=True)
    if time.time()-last>60: last=time.time(); print(n,dict(st),flush=True)
print(SEED,n,dict(st))
