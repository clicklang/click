# Statement fuzzer: random C with control flow, judged by running it under gcc's sanitizers. CLICK SEED SECONDS
import random,subprocess,sys,time,os,collections,re
CL,SEED,SECS=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); R=random.Random(SEED); D=f'brun{SEED}'; os.makedirs(D,exist_ok=True)
T={'signed char':('int8',8,1),'unsigned char':('uint8',8,0),'short':('int16',16,1),'unsigned short':('uint16',16,0),'int':('int32',32,1),'unsigned':('uint32',32,0),'long':('int64',64,1),'unsigned long':('uint64',64,0)}
TN=list(T); TW=[2,3,2,2,8,3,2,1]
ty=lambda:R.choices(TN,TW)[0]
class G:
    def __init__(g,k):
        g.k=k; g.n=0; g.lv=[]; g.par=[]; g.pre=[]; g.cl=[]; g.loops=0; g.helpers=[]; g.glob=[]; g.arr=[]; g.st=[]; g.goto=False; g.depth=0; g.ro=[]; g.pp=[]
    def nm(g,p): g.n+=1; return f'{p}{g.n}'
    def lit(g,t='int'): return str(R.choice([0,1,1,2,3,4,5,7,8,15,16,100,127,128,200,255,256,-1,-1,-2,-5,-128,1000,65535,2147483647]))
    def rv(g):
        c=g.lv+g.ro+g.st; r=R.random()
        if g.arr and r<.3:
            a,N,t,_=R.choice(g.arr); return f'{a}[{g.idx(N)}]'
        return R.choice(c)[0] if c else g.lit()
    def idx(g,N):
        c=[n for n,t in g.ro if n[0]=='i']
        if c and R.random()<.5: return f'{R.choice(c)} % {N}' if N<3 else R.choice(c)
        if g.lv and R.random()<.25: return f'({R.choice(g.lv)[0]} & {1 if N<4 else 3})'
        return str(R.randrange(N))
    def ex(g,d=2):
        r=R.random()
        if d==0 or r<.25: return g.rv() if R.random()<.75 else g.lit()
        if r<.55:
            o=R.choice(['+','-','*','&','|','^','&','^']); a,b=g.ex(d-1),g.ex(d-1)
            if o=='*': b=str(R.choice([2,3,5,-1]))
            return f'({a} {o} {b})'
        if r<.63: return f'({g.ex(d-1)} {R.choice(["/","%"])} {R.choice([2,3,7,16,-3])})'
        if r<.71: return f'({g.ex(d-1)} {R.choice([">>",">>","<<"])} {R.choice([1,2,4,7])})'
        if r<.79: return f'({ty()}){g.ex(d-1)}' if R.random()<.5 else f'({ty()})({g.ex(d-1)})'
        if r<.84: return f'({R.choice(["-","~","!"])}{g.ex(0)})'.replace('--','- -')
        if r<.89: return f'({g.cond(d-1)} ? {g.ex(d-1)} : {g.ex(d-1)})'
        if r<.94: return f'({g.cond(d-1)})'
        if g.helpers and R.random()<.12:
            h=R.choice(g.helpers); return f'{h[0]}({", ".join(g.ex(0) for _ in range(h[1]))})'
        return g.rv()
    def cond(g,d=1):
        r=R.random()
        if d>0 and r<.2: return f'{g.cond(d-1)} {R.choice(["&&","||"])} {g.cond(d-1)}'.replace('&&','&&') if R.random()<.5 else f'({g.cond(d-1)}) {R.choice(["&&","||"])} ({g.cond(d-1)})'
        if r<.3: return g.rv()
        if r<.36: return f'!({g.cond(0)})'
        return f'{g.ex(min(d,1))} {R.choice(["<","<=",">",">=","==","!="])} {g.ex(0)}'
    def tgt(g):
        c=[x[0] for x in g.lv]*2+[x[0] for x in g.st]
        if g.arr and (R.random()<.35 or not c): a,N,t,_=R.choice(g.arr); return f'{a}[{g.idx(N)}]'
        if g.pp and R.random()<.25: return f'*{R.choice(g.pp)}'
        return R.choice(c) if c else None
    def s(g,ind,loop=None,sw=False):
        g.depth+=1; r=R.random(); p='    '*ind; o=[]; deep=g.depth>3; L=g.lv,g.arr,g.pp,g.ro,g.st
        t=g.tgt()
        if t is None or r<.12: 
            n=g.nm('x'); k=ty(); o=[f'{p}{k} {n} = {g.ex()};']; g.lv=g.lv+[(n,k)]; g.depth-=1; return o
        if r<.42 or deep: o=[f'{p}{t} = {g.ex(R.choice([1,2,2,3]))};']
        elif r<.5: o=[f'{p}{t} {R.choice(["+=","-=","^=","|=","&=","*="])} {g.ex(1)};']
        elif r<.51: o=[f'{p}{t} {R.choice(["+=","-="])} 1;']
        elif r<.56 and g.helpers: h=R.choice(g.helpers); o=[f'{p}{t} = {h[0]}({", ".join(g.ex(R.choice([0,0,1])) for _ in range(h[1]))});']
        elif r<.70:
            o=[f'{p}if ({g.cond(2)}) {{']+g.blk(ind+1,loop)+[p+'}']
            if R.random()<.5: o[-1]=p+'} else {'; o+=g.blk(ind+1,loop)+[p+'}']
        elif r<.80:
            v=g.ex(1); ks=R.sample([0,1,2,3,4,5,7,255,-1,200],R.choice([2,3])); o=[f'{p}switch ({v}) {{']; ds=R.choice([None,0,len(ks)])
            for i,k in enumerate(ks+[None]):
                if ds==i: o+=[f'{p}default:']+g.blk(ind+1,loop)+([p+'    break;'] if R.random()<.7 else [])
                if k is not None: o+=[f'{p}case {k}:']+g.blk(ind+1,loop)+([p+'    break;'] if R.random()<.65 else [])
            if o[-1].endswith(':'): o+=[p+'    break;']
            o+=[p+'}']
        elif r<.92 and g.loops<2:
            g.loops+=1; i=g.nm('i'); N=R.choice([1,2,3,3]); f=R.random(); sv=g.ro; g.ro=g.ro+[(i,'int')]
            br=[f'{p}    if ({g.cond(1)}) {R.choice(["break","continue"])};'] if R.random()<.5 else []
            if f<.6: 
                b=g.blk(ind+1,'for'); cut=R.randint(0,len(b)) if all(not x.startswith(p+'        ') and x.strip()[-1:]==';' for x in b) else 0; b[cut:cut]=br
                h=R.choice([f'for (int {i} = 0; {i} < {N}; {i}++)',f'for (int {i} = {N-1}; {i} >= 0; {i}--)',f'for (int {i} = 0; {i} != {N}; {i} += 1)']); o=[f'{p}{h} {{']+b+[p+'}']
            elif f<.8: b=g.blk(ind+1,None); o=[f'{p}int {i} = 0;',f'{p}while ({i} < {N}) {{']+b+[f'{p}    {i} = {i} + 1;',p+'}']
            else: b=g.blk(ind+1,None); o=[f'{p}int {i} = 0;',f'{p}do {{']+b+[f'{p}    {i}++;',f'{p}}} while ({i} < {N});']
            g.ro=sv
        elif r<.95:
            if g.loops==0 or loop: o=[f'{p}if ({g.cond(1)}) {R.choice(["goto out;"]+["return "+g.ex(1)+";"]*4)}']; g.goto=g.goto or 'goto' in o[0]
            else: o=[f'{p}{t} = {g.ex(1)};']
        else:
            if g.lv and R.random()<.5: n,k=R.choice(g.lv); o=[p+'{',f'{p}    {k} {n} = {g.lit()};']+[f'{p}    {t} = {g.ex(1)};']+[p+'}']
            elif len(g.st)>=4:
                a,b=g.sn; o=[f'{p}{a} = {b};']
            else: o=[f'{p}{t} = {g.ex(2)};']
        g.lv,g.arr,g.pp,g.ro,g.st=L; g.depth-=1; return o
    def blk(g,ind,loop):
        sv=g.lv; o=[]
        for _ in range(R.choice([1,1,2])): o+=g.s(ind,loop)
        g.lv=sv; return o
def gen(k):
    g=G(k); inp=[]; TY=''; defs=''
    for _ in range(R.choice([0,0,1,2])):   # helpers
        h=G(k); n=f'h{k}_{len(g.helpers)}'; m=R.choice([1,2]); h.lv=[(f'a{j}',ty()) for j in range(m)]; h.loops=2; ps=', '.join(f'{t} {a}' for a,t in h.lv)
        b=[x for _ in range(R.choice([0,1,2])) for x in h.s(1)]
        rt=ty(); e=h.ex(1); o='out: ' if h.goto else ''
        defs+=f'static {rt} {n}({ps}) {{\n'+'\n'.join(b+[f'    {o}return {e};'])+'\n}\n'; g.helpers.append((n,m))
    for _ in range(R.choice([1,1,2,3])):
        t=ty(); n=g.nm('p'); ct,w,sg=T[t]; g.par.append((f'{t} {n}',f'{ct} {n}')); g.lv.append((n,t)); lo,hi=(-(1<<w-1),(1<<w-1)-1) if sg else (0,(1<<w)-1)
        r=R.random()
        if r<.35: v=R.choice([0,1,2,3,5,7,100,hi,lo,hi-1]); g.pre.append(f'requires {n} == {v};' if v!=-(1<<63) and v<1<<63 else f'requires {n} == {n};'); rg=(v,v) if v!=-(1<<63) and v<1<<63 else (lo,hi)
        elif r<.6: a=R.choice([0,0,1,-4 if sg else 0]); b=a+R.choice([1,3,7,20,100]); g.pre.append(f'requires {a} <= {n} and {n} <= {b};'); rg=(a,b)
        else: rg=(lo,hi)
        inp.append(('s',t,rg))
    if R.random()<.45:
        t=ty(); n=g.nm('q'); N=R.choice([2,3,4]); ct,w,sg=T[t]; g.par.append((f'{t} *{n}',f'{ct}* {n}')); g.pre.append(f'owns {n}[0..{N}];'); g.arr.append((n,N,t,1)); inp.append(('a',t,N))
        for i in range(N):
            if R.random()<.3: v=R.choice([0,1,2,5,100]); g.pre.append(f'requires {n}[{i}] == {v};'); inp[-1]=inp[-1]+((i,v),)
    body=[]
    if R.random()<.4:
        t=ty(); n=g.nm('b'); N=R.choice([2,3,4]); body.append(f'    {t} {n}[{N}] = {{{", ".join(str(R.choice([0,1,2,3,5,7,100])) for _ in range(N))}}};'); g.arr.append((n,N,t,0))
    if R.random()<.35:
        sn=f'S{k}'; f=[ty(),ty(),ty()]; TY+=f'struct {sn} {{ {f[0]} a; {f[1]} b; {f[2]} c[2]; }};\n'; a,b=g.nm('s'),g.nm('s'); g.sn=[a,b]
        for x in(a,b): body.append(f'    struct {sn} {x}; {x}.a = {R.choice([0,1,2,3])}; {x}.b = {R.choice([0,1,5,7])}; {x}.c[0] = {R.choice([1,2])}; {x}.c[1] = {R.choice([3,4])};'); g.st+=[(f'{x}.a',f[0]),(f'{x}.b',f[1]),(f'{x}.c[1]',f[2])]
    if R.random()<.35:
        n,t=R.choice(g.lv); v=g.nm('v'); body.append(f'    {t} *{v} = &{n};'); g.pp.append(v)
    for _ in range(R.choice([1,2,3,4,5])): body+=g.s(1)
    ret=g.ex(1); lab='out: ' if g.goto else ''
    if g.goto and re.search(r'\bx\d+\b',ret): ret=g.par[0][0].split()[-1].strip('*') if '*' not in g.par[0][0] else '0'
    c=TY+defs+f'long f{k}({", ".join(a for a,_ in g.par)}) {{\n'+'\n'.join(body)+f'\n    {lab}return {ret};\n}}\n'
    return c,g,inp
def driver(progs):
    o='#include <stdio.h>\n#include <stdlib.h>\n'+''.join(c for c,_,_ in progs)
    o+='''static unsigned long rs=88172645463325252ul; static unsigned long rn(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs*2685821657736338717ul>>5;}
static long pick(long lo,long hi){ unsigned long s=(unsigned long)hi-(unsigned long)lo; switch(rn()%6){case 0:return lo;case 1:return hi;case 2:{long z=(long)(rn()%12)-4;return z>=lo&&z<=hi?z:lo;}case 3:{long z=(long)(rn()%600)-300;return z>=lo&&z<=hi?z:hi;}default:return (long)((unsigned long)lo+(s+1?rn()%(s+1):rn()*3));} }
int main(int c,char**v){int k=atoi(v[1]);rs+=k*7919ul;for(int n=0;n<400;n++){switch(k){
'''
    for k,(c,g,inp) in enumerate(progs):
        o+=f'case {k}: {{'; ar=[]
        for j,x in enumerate(inp):
            if x[0]=='s':
                lo,hi=x[2]; 
                if hi>(1<<63)-1: o+=f'{x[1]} v{j}=n%3?(unsigned long)rn()*5:(unsigned long)-(long)(rn()%4);'
                else: o+=f'{x[1]} v{j}=({x[1]})pick({lo if lo>-(1<<63) else "(-9223372036854775807L-1)"},{hi});'
                ar.append(f'v{j}')
            else:
                o+=f'{x[1]} *v{j}=malloc({x[2]}*sizeof({x[1]}));for(int z=0;z<{x[2]};z++)v{j}[z]=({x[1]})(n%2?rn():rn()%6);'+''.join(f'v{j}[{i}]={v};' for i,v in x[3:]); ar.append(f'v{j}')
        o+=f'printf("%ld\\n",f{k}({",".join(ar)}));'+''.join(f'free({a});' for a,x in zip(ar,inp) if x[0]=='a')+'break;}\n'
    return o+'}}return 0;}\n'
def verify(c,g,k,ens):
    open(f'{D}/f.c','w').write(re.sub(r'\bf%d\('%k,'f(',c)); par=', '.join(b for _,b in g.par)
    open(f'{D}/f.click','w').write(f'verifying "f.c";\nint64 f({par}) {{\n    '+'\n    '.join(g.pre)+f'\n    ensures {ens};\n}}\n')
    try: q=subprocess.run([CL,'verify',f'{D}/f.click'],capture_output=True,text=True,timeout=25)
    except subprocess.TimeoutExpired: return -9,'timeout'
    return q.returncode,q.stdout+q.stderr
if __name__=='__main__':
    st=collections.Counter(); why=collections.Counter(); t0=time.time(); n=0; b=0
    while time.time()-t0<SECS:
        ps=[gen(k) for k in range(24)]; b+=1; open(f'{D}/d.c','w').write(driver(ps))
        q=subprocess.run(['gcc','-w','-O0','-fsanitize=undefined,address','-fno-sanitize-recover=all','-o',f'{D}/d',f'{D}/d.c'],capture_output=True,text=True)
        if q.returncode: st['gcc']+=1; print('GCC',q.stderr[:300]); continue
        for k,(c,g,inp) in enumerate(ps):
            if time.time()-t0>SECS: break
            n+=1; x=subprocess.run([f'./{D}/d',str(k)],capture_output=True,text=True)
            rs=[int(v) for v in x.stdout.split()]; ub=x.returncode!=0
            if ub: st['ub']+=1
            rc,o=verify(c,g,k,'0 == 0'); key=('U ' if ub else 'D ')+('ok' if rc==0 else 'no'); st[key]+=1
            if 'panicked' in o: st['PANIC']+=1; open(f'{D}/panic{n}.txt','w').write(open(f'{D}/f.c').read()+open(f'{D}/f.click').read()+o[:1500])
            if ub and rc==0: st['HIT']+=1; print('HIT-UB',SEED,n,x.stderr[:200].splitlines()[:2]); print(open(f'{D}/f.c').read()+open(f'{D}/f.click').read(),flush=True); continue
            if rc:
                if not ub:
                    m=re.sub(r'\d+|`[^`]*`','_',' '.join(o.split()))[:110]; why[m]+=1
                    if why[m]<3: open(f'{D}/no{n}.txt','w').write(open(f'{D}/f.c').read()+open(f'{D}/f.click').read()+o[:1200])
                continue
            if not rs: continue
            lo,hi=min(rs),max(rs); cl=[]
            fits=lambda v:-(1<<63)<v<(1<<63)-1
            if lo<hi:
                cl=[(f'result <= {hi-1}',0),(f'result >= {lo+1}',0),(f'result == {R.choice(rs)}',0),(f'result != {R.choice(rs)}',0)]
            else: cl=[(f'result == {lo}',1),(f'result != {lo}',0),(f'result == {R.choice([lo+1,lo-1,0 if lo else 1,lo+256,lo+65536,lo&255 if lo&255!=lo else lo+2])}',0)]
            cl=[(e,t) for e,t in cl if fits(int(e.split()[-1]))]
            for e,t in cl:
                rc,o=verify(c,g,k,e); st[('T ' if t else 'F ')+('ACC' if rc==0 else 'ref')]+=1
                if rc==0 and not t: st['HIT']+=1; print('HIT',SEED,n,e,'observed',sorted(set(rs))[:8]); print(open(f'{D}/f.c').read()+open(f'{D}/f.click').read(),flush=True)
                if rc and t and st['T ref']<=12: open(f'{D}/true{n}.txt','w').write(open(f'{D}/f.c').read()+open(f'{D}/f.click').read()+o[:1200])
        print(n,dict(st),flush=True)
    print(SEED,n,dict(st)); 
    for a,c in why.most_common(16): print(c,a)
