import random,sys,os,subprocess,re
import g
from concurrent.futures import ThreadPoolExecutor
S=g.S; T=[t for t in g.TY if t!='_Bool']
class M(g.G):
    # lvalues instead of plain variables
    def __init__(s,r):
        super().__init__(r); s.decl=[]; s.loc=[]; s.lv=[]; s.ptr=[]; s.init=[]
        ts=r.sample(T,3)
        for i in range(r.randint(1,2)):
            t=r.choice(ts); n=r.randint(2,4); v=[g.pick(r,t) for _ in range(n)]; nm='AB'[i]
            if r.random()<.6:
                v=[x if 0<=x<2**31 else 5 for x in v]; s.decl.append(f'{t} {nm}[{n}] = {{ {", ".join(map(g.lit,v))} }};')
            else: s.loc.append(f'{t} {nm}[{n}];'); s.init+=[f'{nm}[{k}] = {g.lit(x)};' for k,x in enumerate(v)]
            s.lv+=[(f'{nm}[{k}]',t) for k in range(n)]
        if r.random()<.7:
            f=[(x,r.choice(ts)) for x in 'xyz'[:r.randint(2,3)]]; s.decl.append('struct S { '+' '.join(f'{t} {x};' for x,t in f)+' };')
            (s.decl if r.random()<.6 else s.loc).append('struct S s;'); s.init+=[f's.{x} = {g.lit(g.pick(r,t))};' for x,t in f]
            s.lv+=[(f's.{x}',t) for x,t in f]
            if r.random()<.4: s.loc.append('struct S u;'); s.init.append('u = s;'); s.lv+=[(f'u.{x}',t) for x,t in f]; s.cp=True
        if r.random()<.4:
            w=[r.randint(1,9) for _ in range(3)]; ty=[r.choice(['unsigned','int']) for _ in w]
            s.decl.append('struct F { '+' '.join(f'{t} {x} : {b};' for x,t,b in zip('klm',ty,w))+' };')
            s.loc.append('struct F b;'); s.init+=[f'b.{x} = {r.randint(0,2**(b-1)-1) if b>1 else 0};' for x,b in zip('klm',w)]; s.bf=[f'b.{x}' for x in 'klm']
        else: s.bf=[]
        for i in range(r.randint(1,2)):
            t=r.choice([t for _,t in s.lv]); a=r.choice([x for x,tt in s.lv if tt==t]); nm='pq'[i]
            s.init.append(f'{t} *{nm} = &{a};'); s.ptr.append((nm,t))
        if r.random()<.5:
            t=r.choice(T); s.init.append(f'{t} n = {g.lit(g.pick(r,t))};'); s.lv.append(('n',t))
        s.ro=s.lv+[('*'+p,t) for p,t in s.ptr]+[(b,'int') for b in s.bf]
    def v(s): return s.r.choice(s.ro)[0]
    def tgt(s): return s.r.choice(s.lv+[('*'+p,t) for p,t in s.ptr]*2+[(b,0) for b in s.bf])[0]
    def asg(s):
        r=s.r; x=s.tgt(); k=r.random()
        if k<.35: x2=x if x[0]!='*' else f'({x})'; return f'{x2}{r.choice(["++","--"])}'
        if k<.65: return f'{x} {r.choice(["+=","-=","*=","&=","|=","^=","<<=",">>="])} {s.e(1,False)}'
        return f'{x} = {s.e(r.randint(0,2),False)}'
    def st(s,d):
        r=s.r; k=r.random()
        if k<.14: 
            p,t=r.choice(s.ptr); a=r.choice([x for x,tt in s.lv if tt==t]); return f'{p} = &{a};'
        if k<.17 and getattr(s,'cp',0): return r.choice(['u = s;','s = u;'])
        if d<=0 or k<.7: return s.asg()+';'
        if k<.85: return f'if ({s.e(1,False)}) {{ {s.seq(r.randint(1,2),d-1)} }} else {{ {s.seq(1,d-1)} }}'
        vs=r.sample([0,1,2,3,255,-1],3); return f'switch ((int)({s.v()})) {{ '+' '.join((f'default: ' if i==1 and r.random()<.7 else '')+f'case {v}: {s.st(d-1)}'+r.choice([' break;','']) for i,v in enumerate(vs))+' }'
def prog(seed):
    r=random.Random(seed*7+1); m=M(r); b=m.seq(r.randint(3,7),1)
    return ' '.join(m.decl)+' int main(void) { '+' '.join(m.loc+m.init)+' '+b+f' return {m.v()}; }}\n'
def one(seed):
    src=prog(seed); out=[]
    for cc,o in (('clang','-O0'),('gcc','-O2'),('gcc','-O0')):
        b=f'{S}/p16/n/M{seed}{cc}{o}'; open(b+'.c','w').write('#include <stdio.h>\n#define main f\n'+src+'#undef main\nint main(void) { printf("%d", f()); return 0; }\n')
        p=subprocess.run([cc,'-w',o,*(['-fsanitize=undefined','-fsanitize-trap=undefined'] if cc=='clang' else [] if o=='-O2' else ['-fsanitize=undefined','-fno-sanitize-recover']),b+'.c','-o',b],capture_output=True,text=True)
        if p.returncode: return seed,'CC',src,p.stderr[:200]
        p=subprocess.run([b],capture_output=True,text=True); out.append('UB' if p.returncode else p.stdout); os.remove(b); os.remove(b+'.c')
    out=g.fix(out)
    sp=lambda e: f'int32 main() {{ ensures {e}; }}\n'
    if out[0]=='UB': a=g.click(f'M{seed}u',src,sp('0 == 0')); return seed,'UB-'+a[0],src,a[1][:300]
    if out[0]!=out[1]: return seed,'CCDIFF',src,str(out)
    v=int(out[0]); a=g.click(f'M{seed}t',src,sp(f'result == {g.cl(v,"int")}')); b=g.click(f'M{seed}f',src,sp(f'result == {g.cl(v+1 if v<2**31-1 else v-1,"int")}'))
    c='' if a[0]=='ok' else g.click(f'M{seed}n',src,sp('0 == 0'))[0]
    return seed,f'T-{a[0]} F-{b[0]} {c}',src+f' => {v}',a[1][:400] if a[0]!='ok' else ''
if __name__=='__main__':
    with ThreadPoolExecutor(int(os.environ.get('J','3'))) as ex:
        for s,k,src,o in ex.map(one,range(int(sys.argv[1]),int(sys.argv[2]))): print(f'{s}\t{k}\t'+src.replace('\n',' ')+'\t'+o.replace('\n',' '),flush=True)
