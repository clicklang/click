import random,sys,os,subprocess,re
import g
from concurrent.futures import ThreadPoolExecutor
S=g.S; T8=['unsigned char','signed char','_Bool']
class N(g.G):
    def e(s,d,eff):
        r=s.r
        if d<=0: return s.v() if r.random()<.7 else g.lit(r.choice([0,1,2,3,7,8,15,16,100,127,128,255,256,-1,-5]))
        k=r.random()
        if k<.45:
            o=r.choice('+ - * & | ^ / % << >>'.split()); 
            if o in('/','%'): return f'({s.e(d-1,0)} {o} {r.choice([2,3,7,16,"-3","5u"])})'
            if o in('<<','>>'): return f'({s.e(d-1,0)} {o} {r.choice([1,2,3,4,7])})' if r.random()<.7 else f'({r.choice(["1","255","-1","200u"])} >> ({s.v()} & {r.choice([3,7])}))'
            return f'({s.e(d-1,0)} {o} {s.e(d-1,0)})'
        if k<.62: return f'({s.e(d-1,0)} {r.choice(["<","<=",">",">=","==","!="])} {s.e(d-1,0)})'
        if k<.70: return f'({r.choice(["~","-","!"])}{s.e(d-1,0)})'
        if k<.80: return f'({s.e(d-1,0)} ? {s.e(d-1,0)} : {s.e(d-1,0)})'
        if k<.86: return f'({s.e(d-1,0)} {r.choice(["&&","||"])} {s.e(d-1,0)})'
        return f'(({r.choice([t for t in g.TY if t!="_Bool"])}){s.e(d-1,0)})'
    def asg(s):
        r=s.r; x=s.v(); k=r.random()
        if k<.4: return r.choice([f'{x}++',f'--{x}'])
        if k<.7: return f'{x} {r.choice(["+=","-=","&=","|=","^="])} {s.e(1,0)}'
        return f'{x} = {s.e(1,0)}'
def one(seed):
    r=random.Random(seed*13+5); m=N(r); m.vars=[(v,r.choice(T8)) for v in 'ab'[:r.randint(1,2)]]
    body=m.seq(r.randint(0,2),1); R=r.choice(['int','int','long','unsigned int','unsigned char','signed char']); ret=m.e(r.randint(1,3),0)
    ps=', '.join(f'{t} {v}' for v,t in m.vars); src=f'{R} f({ps}) {{ {body} return {ret}; }}\n'
    b=f'{S}/p16/n/Y{seed}'
    loops=''.join(f'for (int i{v} = {g.TY[t][1]}; i{v} <= {g.TY[t][2]}; i{v}++) ' for v,t in m.vars); al=', '.join(f'i{v}' for v,_ in m.vars)
    open(b+'.c','w').write('#include <stdio.h>\n'+src+f'int main(void) {{ {loops} printf("%ld\\n",(long)f({al})); return 0; }}\n')
    p=subprocess.run(['clang','-w','-O0','-fsanitize=undefined','-fsanitize-trap=undefined',b+'.c','-o',b],capture_output=True,text=True)
    if p.returncode: return seed,'CC',src,p.stderr[:200]
    p=subprocess.run([b],capture_output=True,text=True); os.remove(b); os.remove(b+'.c')
    ks=', '.join(f'{g.TY[t][0]} {v}' for v,t in m.vars); sp=lambda e: f'{g.TY[R][0]} f({ks}) {{ ensures {e}; }}\n'
    if p.returncode: a=g.click(f'Y{seed}u',src,sp('0 == 0')); return seed,'UB-'+a[0],src,a[1][:300]
    V=list(map(int,p.stdout.split())); 
    from collections import Counter
    c=Counter(V); lo,hi=min(V),max(V); q=min(c,key=c.get); L=lambda v:g.cl(v,R)
    res=[]
    def t(n,e): a=g.click(f'Y{seed}{n}',src,sp(e)); res.append((n,a[0],e if (n[0]=='f' and a[0]!='REF') or a[0] in('INT','TIME') else '',a[1][:200] if a[0] in('INT','TIME') else ''))
    t('n','0 == 0'); t('t1',f'result <= {L(hi)}'); t('t2',f'result >= {L(lo)}')
    t('f1',f'result < {L(hi)}'); t('f2',f'result > {L(lo)}'); t('f3',f'result != {L(q)}')
    miss=next((v for v in range(lo+1,min(hi,lo+400)) if v not in c),None)
    if miss is not None: t('t3',f'result != {L(miss)}')
    if len(m.vars)==1:
        v,ty=m.vars[0]; I=list(range(g.TY[ty][1],g.TY[ty][2]+1)); i=next(j for j,x in enumerate(V) if x==q); 
        x=(('true' if I[i] else 'false') if ty=='_Bool' else L(I[i])); t('f4',f'old({v}) == {x} implies result != {L(q)}'); t('t4',f'old({v}) == {x} implies result == {L(q)}')
    F=[x for x in res if x[0][0]=='f' and x[1]!='REF'] ; X=[x for x in res if x[1] in('INT','TIME')]
    return seed,('BAD' if any(x[1]=='ok' for x in F) else 'INT' if X else 'fine')+' '+' '.join(f'{n}:{k}' for n,k,_,_ in res),src+f' lo={lo} hi={hi} rare={q}',str([x for x in res if x[2]])
if __name__=='__main__':
    with ThreadPoolExecutor(int(os.environ.get('J','3'))) as ex:
        for s,k,src,o in ex.map(one,range(int(sys.argv[1]),int(sys.argv[2]))): print(f'{s}\t{k}\t'+src.replace('\n',' ')+'\t'+o.replace('\n',' '),flush=True)
