import random,sys,os,re
import a
SZ={'char':1,'short':2,'int':4,'long':8}; K={'char':'int8','short':'int16','int':'int32','long':'int64'}
def al(x,k): return (x+k-1)//k*k
def mk(R,i):
    ss=[]
    for d in range(R.randint(1,3)):
        fs=[];o=0;A=1
        for j in range(R.randint(1,4)):
            if ss and R.random()<.45: s=R.choice(ss); n=R.choice([0,0,2,3]); t=('S',s); sz,ali=s['sz'],s['al']
            else: b=R.choice(list(SZ)); n=R.choice([0,0,2,3,5]); t=('B',b); sz=ali=SZ[b]
            o=al(o,ali); A=max(A,ali); fs.append((f'm{j}',t,n,o,sz)); o+=sz*(n or 1)
        ss.append(dict(name=f'q{d}',fs=fs,sz=al(o,A),al=A))
    return ss
def dec(ss): return ''.join(f"struct {s['name']} {{ "+' '.join((('struct '+t[1]['name']) if t[0]=='S' else t[1])+f' {n}'+(f'[{k}]' if k else '')+';' for n,t,k,o,z in s['fs'])+' };\n' for s in ss)
def one(sd):
    R=random.Random(sd); ss=mk(R,sd); top=ss[-1]; e='n->'; off=0; s=top; ends=[]
    while True:
        n,t,k,o,z=R.choice(s['fs']); off+=o; e+=n; ends.append(off+z*(k or 1))
        if t[0]=='S' and (k==0) and R.random()<.8: e+='.'; s=t[1]; continue
        if t[0]=='S' and k and R.random()<.8: j=R.randrange(k); e+=f'[{j}].'; off+=j*z; ends.append(off+z); s=t[1]; continue
        break
    T=('struct '+t[1]['name']) if t[0]=='S' else t[1]; end=off+z*(k or 1); cl=e if k else '&'+e; form=f'{T} *q = {e} + {k};' if k else f'{T} *q = &{e} + 1;'
    N='struct '+top['name']; m=R.choice(['call','call','fwd','counted','ens','cl'])
    size=R.choice([end-1,end,end+1,max(ends),max(ends)-1,off,off+1,top['sz'],R.randint(1,top['sz'])]); size=max(size,1)
    g=f'int g({N} *n) {{ {form} return 0; }}\n'; gk=f'int32 g({N}* n) {{ requires defined({cl}); ensures result == 0; }}\n'
    f=lambda c:f'int f(void) {{ {N} *n = malloc({size}); if (n == 0) {{ return 0; }} {c} free(n); return 0; }}\n'
    H='#include <stdlib.h>\n'+dec(ss); bad=end>size; full=size>=max(ends)
    if m=='call': c,k_=g+f('g(n);'),gk+a.KF
    elif m=='fwd': c,k_=g+f'int h({N} *n) {{ g(n); return 0; }}\n'+f('h(n);'),gk+gk.replace(' g(',' h(')+a.KF
    elif m=='ens': c,k_=g+f('g(n);'),gk+a.E0+a.BY(f'have defined({cl}) by {{ close(); }} step();')
    elif m=='cl':
        it=f'{e}[0]' if k else e
        if t[0]=='S': c,k_=g+f('g(n);'),gk+a.KF
        else: c,k_=g+f'int h({N} *n) {{ g(n); return 0; }}\n'+f('h(n);'),gk+f'int32 h({N}* n) {{ owns uninitialized({it}); ensures result == 0; }}\n'+a.KF
    else:
        i=R.choice(['0','c - 1','c','c - 2']); ok=R.choice(['1 <= c','2 <= c','c == 1']); size=None
        full=(i=='c - 1') or (i=='0') or (i=='c - 2' and ok=='2 <= c')
        bad=(i=='c') or (i=='c - 2' and ok!='2 <= c')
        if i=='c' and end<=0: bad=False
        c=g+f'int f(int c) {{ {N} *n = malloc(c * sizeof({N})); if (n == 0) {{ return 0; }} g(n + ({i})); free(n); return 0; }}\n'
        k_=gk+f'int32 f(int32 c) {{ requires {ok} and c <= 9; ensures result == 0; }}\n'
    return (f'{"F" if bad else "T" if full else "P"}r_{sd}_{m}',H+c,k_)
if __name__=='__main__':
    lo,hi=map(int,sys.argv[2].split(':')); bs=sys.argv[1].split(',')
    from concurrent.futures import ThreadPoolExecutor
    cs=[one(i) for i in range(lo,hi)]
    with ThreadPoolExecutor(2) as ex:
        for c,rs in zip(cs,ex.map(lambda c:[a.run(b,c) for b in bs],cs)): print(c[0],*[r[0] for r in rs],rs[-1][1][:300],flush=True)
