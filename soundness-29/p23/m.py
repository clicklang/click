import random,sys as _s,os as _o
_s.path.insert(0,_o.environ['S']+'/p20')
import random,subprocess,os,sys,re
from concurrent.futures import ThreadPoolExecutor
from g import S,TY,lit,ck
def one(seed,bs):
    R=random.Random(seed*23+11); nv=R.choice([1,1,2]); vs=[]
    for v in 'ij'[:nv]:
        t=R.choice(['int','unsigned','long','unsigned long','int','long','short','unsigned char','signed char']); k,lo,hi=TY[t]; w=R.choice([R.randint(0,6),R.randint(0,40),R.choice([64,130,260])])
        a=R.choice([0,-1,-3,125,126,128,253,255,256,32765,32767,65533,65536,2**31-3,2**31,2**32-2,2**32,2**32+125,2**63-3,2**63,2**64-4,-129,-130,-32769,-32770,-2**31,-2**63,-2**32-1,-256,-65536,384,lo,hi-w]); a=max(lo,min(a,hi-w)); vs.append((v,t,k,a,a+w))
    def cast(e): return f'({R.choice(["short","signed char","unsigned char","unsigned short","short","signed char"])}){e}'
    def msk(t):
        w={'int':32,'unsigned':32,'long':64,'unsigned long':64,'short':16,'unsigned char':8,'signed char':8}[t]
        c=R.choice([0,1,2,3,4,5,6,7,8,15,16,127,128,255,256,32768,65535,65536,2**31-1,2**31-2,2**30,-1,-2,-4,-8,-128,-256,-65536,-2**31,2**31,2**32-1,2**32-2,2**32-4,2**31+1,2**32,2**63-1,-2**63,2**63,2**64-1,2**64-8])
        if c<0: return R.choice([f'({c+1} - 1)',f'(~{-c-1})']) if c>=-2**31 else R.choice([f'({c+1}L - 1)',f'(~{-c-1}L)'])
        if c<2**31: return R.choice([str(c)]*4+[f'{c}u',f'{c}L',f'{c}UL',hex(c)])
        if c<2**32: return R.choice([f'{c}u',f'{c}L',f'{c}UL',hex(c)])
        return f'{c}L' if c<2**63 else f'{c}UL'
    def tm(d=0):
        v,t,*_=R.choice(vs); r=R.random()
        if r<.45: return R.choice([f'({v} & {msk(t)})',f'({msk(t)} & {v})'])
        if r<.55: return f'(({v} {R.choice("+-*")} {R.randint(1,3)}) & {msk(t)})'
        if r<.63: return cast(f'({v} & {msk(t)})')
        if r<.71: return f'({cast(v)} & {msk(t)})'
        if r<.76: return f'(({v} & {msk(t)}) & {msk(t)})'
        if r<.81: return f'(({v} & {msk(t)}) >> {R.randint(1,3)})'
        if r<.86: return f'(({v} >> {R.randint(1,3)}) & {msk(t)})'
        if r<.90 and len(vs)>1: return f'({vs[0][0]} & {vs[1][0]})'
        if r<.94: return f'({R.choice(["long","int","unsigned","unsigned long"])})({v} & {msk(t)})'
        return v
    e=tm(); r=R.random()
    if r<.35: e=f'{e} {R.choice("++-*")} {R.choice([tm(),str(R.randint(1,3))])}'
    elif r<.6: e=f'({e} {R.choice(["<","<=","==","!=",">",">="])} {R.choice([tm(),R.choice(vs)[0],msk("int")])})'
    rt=R.choice(['long','long','int','short','signed char','unsigned char','unsigned long']); 
    m='#include <stdio.h>\n'+f'{rt} f({", ".join(t+" "+v for v,t,*_ in vs)}) {{ return {e}; }}\n'+'int main(void) { __int128 mn = 0, mx = 0; int s = 0; '
    for v,t,k,lo,hi in vs: m+=f'for (int c{v} = 0; c{v} <= {hi-lo}; c{v}++) {{ {t} {v} = ({t})({lit(lo,t)} + ({t})c{v}); '
    m+=f'__int128 x = f({", ".join(v[0] for v in vs)}); if (!s || x < mn) mn = x; if (!s || x > mx) mx = x; s = 1; '+'}'*nv
    m+=' printf("%d %lu %d %lu", mn < 0, (unsigned long)(mn < 0 ? -mn : mn), mx < 0, (unsigned long)(mx < 0 ? -mx : mx)); return 0; }\n'
    b=f'{S}/p23/n/c{seed}'; open(b+'.c','w').write(m); p=subprocess.run(['clang','-w','-O0','-fsanitize=undefined','-fsanitize-trap=undefined',b+'.c','-o',b],capture_output=True,text=True)
    if p.returncode: return f'CC{seed} {p.stderr[:200]}'
    p=subprocess.run([b],capture_output=True,text=True); os.remove(b); os.remove(b+'.c')
    ks=', '.join(f'{k} {v}' for v,t,k,*_ in vs); rq=' '.join((f'requires {ck(lo)} <= {v};' if lo or t!='unsigned long' else '')+f' requires {v} <= {ck(hi)};' for v,t,k,lo,hi in vs)
    src=f'{rt} f({", ".join(t+" "+v for v,t,*_ in vs)}) {{ return {e}; }}\n'
    def cl(tag,en,s=src):
        o=[]
        for bn in bs:
            d=f'{S}/p23/run/{bn}'; os.makedirs(d,exist_ok=True); f=f'{d}/c{seed}{tag}.md'; open(f,'w').write(f'# x\n```c filename=t.c\n{s}```\n```click\nverifying "t.c";\n{TY[rt][0]} f({ks}) {{ {rq} ensures {en}; }}\n```\n```expect\npass\n```\n')
            try: q=subprocess.run([f'{S}/bin/click-{bn}','verify',f],capture_output=True,text=True,timeout=60); z=q.stdout+q.stderr; o.append('ok' if q.returncode==0 else 'INT' if 'internal error' in z or 'panicked' in z else 'REF')
            except subprocess.TimeoutExpired: o.append('TIME')
        return ','.join(o)
    if p.returncode: return f'U{seed} F:{cl("u","0 == 0")} ## {rq} {src.strip()}'
    a,b_,c,d=map(int,p.stdout.split()); mn=-b_ if a else b_; mx=-d if c else d; L=TY[rt][1:]
    r=[f'T:{cl("t",f"{ck(mn)} <= result and result <= {ck(mx)}")}']
    if mn+1<=L[1]: r.append(f'F:{cl("lo",f"{ck(mn+1)} <= result")}')
    if mx-1>=L[0]: r.append(f'F:{cl("hi",f"result <= {ck(mx-1)}")}')
    N=mx if 0<mx<=40 and mn>=0 else 0
    if N: 
        s2=lambda n:f'{rt} f({", ".join(t+" "+v for v,t,*_ in vs)}) {{ char a[{n}]; a[{e}] = 1; return 0; }}\n'
        r.append(f'F:{cl("ar","0 == 0",s2(N))}'); r.append(f'T:{cl("at","0 == 0",s2(N+1))}')
    return f'D{seed} '+' '.join(r)+f' ## {rq} {src.strip()} [{mn},{mx}]'
if __name__=='__main__':
    lo,hi=map(int,sys.argv[2].split(':'))
    with ThreadPoolExecutor(int(os.environ.get('J','3'))) as ex:
        for l in ex.map(lambda x:one(x,sys.argv[1].split(',')),range(lo,hi)): print(l,flush=True)
