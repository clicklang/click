# Integer type-edge fuzzer. Random C on mixed widths, bit-fields, enums and _Bool with parameters fixed near type limits,
# judged by gcc and clang under -fsanitize=undefined (every input value is run). CLICK SEED SECONDS
import random,subprocess,sys,time,os,collections
CL,SEED,SECS=os.path.abspath(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]); R=random.Random(SEED); D=f'wrun{SEED}'; os.makedirs(D,exist_ok=True)
T={'signed char':('int8',8,1),'unsigned char':('uint8',8,0),'short':('int16',16,1),'unsigned short':('uint16',16,0),'int':('int32',32,1),'unsigned':('uint32',32,0),'long':('int64',64,1),'unsigned long':('uint64',64,0)}
TN=list(T); TW=[3,3,2,2,5,3,3,3]
def rng(t): _,b,s=T[t]; return (-(1<<b-1),(1<<b-1)-1) if s else (0,(1<<b)-1)
def edge(t):
    lo,hi=rng(t); c=[lo,lo+1,hi,hi-1,0,1,2,3,7,-1,-2,31,32,63,127,128,200,255,256,65535,hi//2,hi//2+1]; return R.choice([x for x in c if lo<=x<=hi])
def lit():
    v=R.choice([0,1,1,2,3,5,7,8,15,16,31,32,63,127,128,255,256,1000,32767,65535,65536,2147483647]); s=R.choice(['','','','','u','l','ul'])
    if R.random()<.12: return R.choice(['4294967295u','(-2147483647 - 1)','(-9223372036854775807l - 1)','18446744073709551615ul','4294967296l'])
    return (f'(-{v}{s})' if R.random()<.2 else f'{v}{s}')
class P: pass
def prog():
    p=P(); p.v=[]; p.par=[]; p.body=[]; n=[0]; p.bf=[]
    for i in range(R.choice([1,1,2,2])):
        t=R.choices(TN,TW)[0]; v=edge(t); hi=min(rng(t)[1],v+R.choice([0,0,0,1,2])); p.par.append((f'p{i}',t,v,hi)); p.v.append(f'p{i}')
    def atom():
        r=R.random(); return R.choice(p.v+p.bf) if r<.72 else lit() if r<.97 else R.choice(['EA','EB','UA','UB'])
    def ex(d):
        if d<=0 or R.random()<.15: return atom()
        r=R.random()
        if r<.42: return f'({ex(d-1)} {R.choice(["+","-","*","&","|","^","+","-"])} {ex(d-1)})'
        if r<.56: return f'({ex(d-1)} {R.choice(["<<",">>",">>"])} {R.choice([str(R.choice([0,1,3,7,8,15,16,31,32,63])),"("+ex(d-1)+" & "+R.choice(["7","15","31","63"])+")",atom()])})'
        if r<.66: return f'({ex(d-1)} {R.choice("/%")} {R.choice([atom(),"-1","3","(-7)","256","("+atom()+" | 1)"])})'
        if r<.76: return f'({R.choice("-~!")}{ex(d-1)})'
        if r<.90: return f"(({R.choice(TN)}){ex(d-1)})" if R.random()<.85 else f"(!!{ex(d-1)})"
        if r<.96: return f'({ex(d-1)} {R.choice(["<","<=","==","!=",">",">="])} {ex(d-1)})'
        return f'({ex(d-1)} {R.choice(["<","==","&&","||"])} {ex(d-1)} ? {ex(d-1)} : {ex(d-1)})'
    def new(t,e): n[0]+=1; x=f'x{n[0]}'; p.body.append(f'{t} {x} = {e};'); p.v.append(x); return x
    if R.random()<.3:
        f=[('a',R.choice([1,2,3,5,7])),('b',R.choice([1,4,8,9,12])),('c',R.choice([1,3,16,31]))]; k=[R.choice(['int','unsigned','unsigned int','signed int']) for _ in f]
        p.st='struct bits%d { '+' '.join(f'{t} {m} : {w};' for t,(m,w) in zip(k,f))+' };'; p.body.append('struct bits%d s;')
        for m,_ in f: p.body.append(f's.{m} = {ex(1)};')
        p.bf=[f's.{m}' for m,_ in f]
    else: p.st=''
    if R.random()<.15: n[0]+=1; x=f'x{n[0]}'; p.body.append(f'enum {R.choice(["es","eu"])} {x} = {R.choice(["EA","EB"])};'.replace('eu x','eu x') if R.random()<.5 else f'_Bool {x} = {ex(1)};'); p.v.append(x)
    for _ in range(R.choice([1,2,3,4])):
        r=R.random(); lv=R.choice(p.v+p.bf*2)
        if r<.4: new(R.choices(TN+['_Bool'],TW+[1])[0],ex(2))
        elif r<.7: o=R.choice(['+=','-=','*=','&=','|=','^=','<<=','>>=','/=','%=','+=']); e=ex(1); e=R.choice(['1','3','7','8','15']) if o in('<<=','>>=') and R.random()<.6 else e; p.body.append(f'{lv} {o} {e};')
        elif r<.85: s=R.choice(['%s++;','%s--;','++%s;','--%s;']); p.body.append(s%lv)
        elif r<.93:
            t=R.choice(TN); n[0]+=1; x=f'x{n[0]}'; lv=R.choice(p.v); p.body.append(f'{t} {x} = {R.choice(["%s++","++%s","--%s","%s--"])%lv};'); p.v.append(x)
        else: p.body.append(f'if ({ex(1)}) {{ {lv} = {ex(1)}; }}')
    p.rt=R.choices(TN,TW)[0]; p.ret=ex(1) if R.random()<.5 else p.v[-1]
    return p
HD='enum es { EA = -1, EB = 200 };\nenum eu { UA = 0, UB = 4000000000u };\n'
def src(p,k): return ((p.st%k)+'\n' if p.st else '')+f'{p.rt} f{k}({", ".join(t+" "+n for n,t,_,_ in p.par)}) {{ {" ".join(b%k if b.startswith("struct bits%d") else b for b in p.body)} return {p.ret}; }}\n'
def judge(ps):
    c='#include <stdio.h>\n#include <unistd.h>\n#include <sys/wait.h>\n'+HD; m=''; ks=[]
    for k,p in enumerate(ps):
        c+=src(p,k); vs=[[]]
        for n,t,lo,hi in p.par: vs=[a+[x] for a in vs for x in range(lo,hi+1)]
        for a in vs:
            args=','.join(f'({t})({"-9223372036854775807l-1" if x==-(1<<63) else str(x)+("ul" if x>=1<<63 else "l")})' for x,(n,t,_,_) in zip(a,p.par)); ks.append(k)
            f='%lu' if not T[p.rt][2] else '%ld'; m+=f'R(printf("{f}\\n",({"unsigned " if f=="%lu" else ""}long)f{k}({args})));\n'
    c+='#define R(e) do{ fflush(stdout); int s; if(!fork()){ e; fflush(stdout); _exit(0);} wait(&s); if(s) { printf("U\\n"); fflush(stdout);} }while(0)\nint main(void){\n'+m+'}\n'; open(f'{D}/b.c','w').write(c); out=[]
    for cc,fl in (('gcc',['-O0','-fsanitize=undefined','-fno-sanitize-recover=all']),('clang',['-O0','-fsanitize=undefined','-fsanitize-trap=undefined']),('gcc',['-O2'])):
        q=subprocess.run([cc,*fl,'-w','-o',f'{D}/b',f'{D}/b.c'],capture_output=True,text=True)
        if q.returncode: print('compile',cc,q.stderr[:500]); return None
        out.append(subprocess.run([f'{D}/b'],stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True).stdout.split())
    res=[[] for _ in ps]
    for i,k in enumerate(ks):
        g,cl,o2=(o[i] for o in out)
        if 'U' in (g,cl): res[k].append('U' if g==cl else 'D')
        else: res[k].append(int(g) if g==cl==o2 else 'X')
    return res
def verify(p,en):
    open(f'{D}/f.c','w').write(HD+src(p,0)); rq=''.join(f' requires to_integer({n}) == {lo};' if lo==hi else f' requires {lo} <= to_integer({n}) and to_integer({n}) <= {hi};' for n,t,lo,hi in p.par)
    open(f'{D}/f.click','w').write(f'verifying "f.c";\n{T[p.rt][0]} f0({", ".join(T[t][0]+" "+n for n,t,_,_ in p.par)}) {{{rq} ensures {en}; }}\n')
    try: q=subprocess.run([CL,'verify',f'{D}/f.click'],capture_output=True,text=True,timeout=40)
    except subprocess.TimeoutExpired: return -9,'timeout'
    return q.returncode,q.stdout+q.stderr
def show(k): print('HIT',SEED,k); print(open(f'{D}/f.c').read()+open(f'{D}/f.click').read(),flush=True)
st=collections.Counter(); why=collections.Counter(); t0=last=time.time(); n=0
while time.time()-t0<SECS:
    ps=[prog() for _ in range(60)]; rs=judge(ps)
    if not rs: st['bad batch']+=1; continue
    for p,r in zip(ps,rs):
        if time.time()-t0>SECS: break
        n+=1
        if 'X' in r or 'D' in r: st['compilers differ']+=1; ('X' in r) and open(f'{D}/x{n}.c','w').write(src(p,0)+str(r)); continue
        const=len(r)==1
        if 'U' in r:
            if len(r)<4 or r.count('U')>0:
                rc,o=verify(p,'0 == 0'); st['undefined '+('ACCEPT' if rc==0 else 'refused')]+=1
                if rc==0: show(f'undefined {r}')
            continue
        lo,hi=min(r),max(r); rc,o=verify(p,f'to_integer(result) == {lo}' if lo==hi else f'{lo} <= to_integer(result) and to_integer(result) <= {hi}')
        if 'panicked' in o: st['PANIC']+=1; i=o.index('panicked'); w=o[i:i+170].replace('\n',' '); why['P '+w]+=1; why['P '+w]<3 and open(f'{D}/panic{n}.txt','w').write(open(f'{D}/f.c').read()+open(f'{D}/f.click').read()+o[:900])
        k=('one ' if const else 'many ')+('bits ' if p.st else ''); st[k+('proved' if rc==0 else 'open')]+=1
        if rc: w=' '.join(o.split())[:75]; why[w]+=1; why[w]<3 and open(f'{D}/open{n}.txt','w').write(open(f'{D}/f.c').read()+open(f'{D}/f.click').read()+o[:900])
        b=T[p.rt][1]; v=R.choice(r); F=[f'to_integer(result) != {v}']
        if lo==hi: F+= [f'to_integer(result) == {w}' for w in {v+1,v-(1<<b),v+(1<<b),v^(1<<R.randrange(b)),-v-1}-{v}]; F=R.sample(F,2)+['0 == 1']
        for e in F:
            c,o=verify(p,e); st['false '+('ACCEPT' if c==0 else 'refused')+(' (proved)' if rc==0 else '')]+=1
            if c==0: show(e+f' values {r}')
    if time.time()-last>60: last=time.time(); print(n,dict(st),flush=True)
print(SEED,n,dict(st))
for a,b in why.most_common(14): print(b,a)
