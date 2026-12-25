import random,subprocess,os,sys,re
from concurrent.futures import ThreadPoolExecutor
S=os.environ['S']; BIN=os.environ.get('B','click-m7c')
TY={'unsigned char':('uint8',0,255),'signed char':('int8',-128,127),'unsigned short':('uint16',0,65535),'short':('int16',-32768,32767),'unsigned int':('uint32',0,2**32-1),'int':('int32',-2**31,2**31-1),'unsigned long':('uint64',0,2**64-1),'long':('int64',-2**63,2**63-1),'_Bool':('bool',0,1)}
def pick(r,t):
    k,lo,hi=TY[t]; return r.choice([lo,hi,0,1,hi//2+1 if hi>1 else 1,hi-1 if hi>1 else 0,max(lo,-1),2 if hi>1 else 1,r.randint(lo,hi),r.randint(max(lo,-9),min(hi,40))])
def lit(v):
    if v<-2**31: return f'(-{-v-1}L - 1)'
    if v<0: return f'(-{-v-1} - 1)' if v==-2**31 else f'(-{-v})'
    return f'{v}' if v<2**31 else f'{v}U' if v<2**32 else f'{v}L' if v<2**63 else f'{v}UL'
class G:
    def __init__(s,r): s.r=r; s.vars=[]; s.used=set()
    def v(s): return s.r.choice(s.vars)[0]
    def e(s,d,eff):
        r=s.r
        if d<=0: return s.v() if r.random()<.75 else lit(r.choice([0,1,2,3,7,31,32,255,256,-1,-5,65535,2147483647,4294967295]))
        k=r.random()
        if k<.40:
            o=r.choice(['+','-','*','/','%','&','|','^','<<','>>','<<','>>']); return f'({s.e(d-1,False)} {o} {s.e(d-1,False)})'
        if k<.62: return f'({s.e(d-1,False)} {r.choice(["<","<=",">",">=","==","!="])} {s.e(d-1,False)})'
        if k<.72: return f'({r.choice(["~","-","!","+"])}{s.e(d-1,eff)})'
        if k<.80: return f'({s.e(d-1,False)} ? {s.e(d-1,eff)} : {s.e(d-1,eff)})'
        if k<.86: return f'({s.e(d-1,False)} {r.choice(["&&","||"])} {s.e(d-1,eff)})'
        if k<.96: return f'(({r.choice(list(TY)[:-1])}){s.e(d-1,eff)})'
        return s.v()
    def asg(s):
        r=s.r; x=s.v(); k=r.random()
        if k<.4: return r.choice([f'{x}++',f'++{x}',f'{x}--',f'--{x}'])
        if k<.8: return f'{x} {r.choice(["+=","-=","*=","/=","%=","&=","|=","^=","<<=",">>="])} {s.e(1,False)}'
        return f'{x} = {s.e(2,False)}'
    def seq(s,n,d): return ' '.join(s.st(d) for _ in range(n))
    def st(s,d):
        r=s.r; k=r.random()
        if d<=0 or k<.45:
            q=r.random()
            if q<.5: return s.asg()+';'
            x=s.v()
            if q<.62:
                # one side effect, result kept in another variable
                y=[v for v,_ in s.vars if v!=x] or [x]; w=r.choice(y); x=x if w!=x else "1" if False else x; return x+'++;' if w==x else f'{w} = {r.choice([x+"++","++"+x,x+"--","--"+x,f"({x} = {s.lit1()})"])};'
            if q<.75: return f'{s.asg()}; {s.asg()};'
            if q<.88: return f'{s.v()} = {s.e(1,False)} ? {s.e(1,False)} : {s.e(1,False)};'
            return f'if ({s.e(1,False)} {r.choice(["&&","||"])} {s.asgp()}) {{ {s.asg()}; }}'
        if k<.62: return f'if ({s.e(2,True)}) {{ {s.seq(r.randint(1,2),d-1)} }} else {{ {s.seq(1,d-1)} }}'
        # switch
        vals=r.sample([0,1,2,3,7,255,-1,40,128,65535,256],r.randint(2,5)); parts=[]; dflt=r.randrange(len(vals)+2)
        for i,v in enumerate(vals):
            if i==dflt: parts.append('default: '+r.choice(['',s.seq(1,d-1)+r.choice([' break;',''])]))
            lab=f'case {v}: '
            parts.append(lab+r.choice(['',s.seq(1,d-1),s.seq(1,d-1)+' break;',s.seq(1,d-1)+' break;']))
        parts.append(f'case 77: {s.asg()};')
        return f'switch ((int)({s.e(1,False)})) {{ {" ".join(parts)} }}'
    def lit1(s): return lit(s.r.choice([0,1,2,5,200,300,70000,-3]))
    def asgp(s):
        x=s.v(); return '('+s.r.choice([x+'++','++'+x,x+'--','--'+x,f'{x} = {s.e(1,False)}'])+')'
def prog(seed):
    r=random.Random(seed); g=G(r); n=r.randint(2,3); P=[]
    for i in range(n):
        t=r.choice(list(TY)[:-1]) if r.random()<.93 else '_Bool'; g.vars.append(('abc'[i],t)); P.append(('abc'[i],t,pick(r,t)))
    t=r.choice(list(TY)[:-1]); loc=''
    body=g.seq(r.randint(1,3),1 if r.random()<.6 else 2); ret=g.e(r.randint(0,2),True)
    R=r.choice([t,'int','long']); return P,body,ret,R
# clang checks the arm of a constant `? :` that is not taken; gcc does not. Undefined only if both say so.
def fix(o):
    if len(o)<3 or o[0].startswith('CC'): return o
    return [o[2],o[1]] if o[0]=='UB' and o[2]!='UB' else o[:2]
def native(seed):
    P,b,ret,R=prog(seed); sig=', '.join(f'{t} {v}' for v,t,_ in P); src=f'{R} f({sig}) {{ {b} return {ret}; }}\n'
    out=[]
    for cc,o in (('clang','-O0'),('gcc','-O2'),('gcc','-O0')):
        d=f'{S}/p16/n/{seed}{cc}{o}'; h='#include <stdio.h>\n'+src+'int main(void){ printf("%s\\n",'+('""' if 0 else '"") ;')+f' {R} x = f({", ".join(lit(v) for _,_,v in P)}); printf((({R})-1)<0 ? "%ld" : "%lu", (long)x); return 0; }}\n'
        open(d+'.c','w').write(h); fl=['-fsanitize=undefined','-fsanitize-trap=undefined'] if cc=='clang' else ['-fno-strict-aliasing'] if o=='-O2' else ['-fsanitize=undefined','-fno-sanitize-recover']
        p=subprocess.run([cc,'-w',o,*fl,d+'.c','-o',d],capture_output=True,text=True)
        if p.returncode: out.append('CC'+p.stderr[:200]); continue
        p=subprocess.run([d],capture_output=True,text=True); out.append('UB' if p.returncode else p.stdout.split()[-1]); os.remove(d); os.remove(d+'.c')
    return P,src,R,fix(out)
def click(name,src,spec):
    f=f'{S}/p16/run/{name}.md'; open(f,'w').write(f'# x\n```c filename=t.c\n{src}```\n```click\nverifying "t.c";\n{spec}```\n```expect\npass\n```\n')
    try: p=subprocess.run([f'{S}/bin/{BIN}','verify',f],capture_output=True,text=True,timeout=60)
    except subprocess.TimeoutExpired: return 'TIME',''
    o=re.sub(r'\s*\n\s*',' | ',p.stdout+p.stderr); return ('ok' if p.returncode==0 else 'INT' if 'internal error' in o or 'panicked' in o else 'REF'),o
def cl(v,R): return f'{v}' if v>=0 else f'0 - {-v}' 
def one(seed):
    P,src,R,out=native(seed)
    if out[0].startswith('CC'): return seed,'CC',src,out[0]
    ks=', '.join(f'{TY[t][0]} {v}' for v,t,_ in P)
    req=' '.join(f'requires {v} == {("true" if x else "false") if t=="_Bool" else cl(x,t)};' for v,t,x in P)
    def spec(e): return f'{TY[R][0]} f({ks}) {{ {req} ensures {e}; }}\n'
    if out[0]=='UB':
        r=click(f'{seed}u',src,spec('0 == 0')); return seed,'UB-'+r[0],src+req,r[1][:300]
    if out[0]!=out[1]: return seed,'CCDIFF',src+req,str(out)
    v=int(out[0]); lo,hi=TY[R][1:]; w=v+1 if v<hi else v-1
    a=click(f'{seed}t',src,spec(f'result == {cl(v,R)}')); b=click(f'{seed}f',src,spec(f'result == {cl(w,R)}'))
    c='' 
    if a[0]!='ok':
        c=click(f'{seed}n',src,spec('0 == 0')); c='/'+c[0]+' '+c[1][:260]
    return seed,f'T-{a[0]} F-{b[0]}'+c[:4],src+req+f' => {v}',(a[1][:300] if a[0]!='ok' else '')+c
if __name__=='__main__':
    os.makedirs(f'{S}/p16/n',exist_ok=True); os.makedirs(f'{S}/p16/run',exist_ok=True)
    a,b=int(sys.argv[1]),int(sys.argv[2])
    with ThreadPoolExecutor(4) as ex:
        for s,k,src,o in ex.map(one,range(a,b)): print(f'{s}\t{k}\t'+src.strip().replace('\n',' ')+'\t'+o.replace('\n',' '),flush=True)
