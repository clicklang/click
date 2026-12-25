import random,sys,os
sys.path.insert(0,os.environ['S']+'/p18'); import rn,a
sys.path.pop(0); import importlib.util as u
def one(sd):
    R=random.Random(sd+90000)
    while 1:
        ss=rn.mk(R,sd); top=ss[-1]; e='n->'; off=0; s=top; path=[]
        while 1:
            n,t,k,o,z=R.choice(s['fs']); off+=o; e+=n; path.append((e,off,z*(k or 1)))
            if t[0]=='S' and k==0 and R.random()<.8: e+='.'; s=t[1]; continue
            if t[0]=='S' and k and R.random()<.8: j=R.randrange(k); e+=f'[{j}].'; off+=j*z; s=t[1]; continue
            break
        if t[0]=='B': break
    T=t[1].replace('char','signed char'); KT=rn.K[t[1]]; c=k or 1; end=off+z*c; cl=e if k else '&'+e; N='struct '+top['name']; arr=e if k else '&'+e
    v=R.randint(0,c); body=R.choice([f'{T} *x = q + {v};',f'{T} *p = q; {T} *x = p + {v};',f'{T} *x = &q[{v}];']); need=off+z*v
    evs=[('no','',None),('dm',f'requires defined({cl}); ',end),('dq',f'requires defined(q + {v}); ' if v else f'requires q != 0; ',need if v else None)]
    if v: evs+=[('vq',f'owns uninitialized(q[0..{v}]); ',need)]
    if k: evs+=[('vm',f'owns uninitialized({e}[0..{max(v,1)}]); ',end)]
    p2=R.choice(path); evs+=[('oth',f'requires defined({"&"+p2[0] if not (p2[0]==e and k) else p2[0]}); ',p2[1]+p2[2] if p2[0]!=e else end)]
    en,ev,shown=R.choice(evs); eq=R.choice([f'requires q == {arr}; ']*3+[f'requires {arr} == q; ',f'requires q == r; requires r == {arr}; '])
    size=R.choice([off,off+1,need-1,need,need+1,end-1,end,top['sz'],off+z]); size=max(1,size)
    bad=v>0 and size<need; full=shown is not None and shown>=need and size>=end and size>=max(x[1]+x[2] for x in path[-1:]) and size>=(shown or 0) or v==0
    H='#include <stdlib.h>\n'+rn.dec(ss).replace('char ','signed char ')
    C=H+f'int h({N} *n, {T} *q, {T} *r) {{ {body} return 0; }}\nint f(void) {{ {N} *n = malloc({size}); if (n == 0) {{ return 0; }} h(n, {arr}, {arr}); free(n); return 0; }}\n'
    Kk=f'int32 h({N}* n, {KT}* q, {KT}* r) {{ {eq}{ev}ensures result == 0; }}\n'+a.KF
    return (f'{"F" if bad else "T" if full else "P"}q_{sd}_{en}',C,Kk)
if __name__=='__main__':
    lo,hi=map(int,sys.argv[2].split(':')); bs=sys.argv[1].split(',')
    from concurrent.futures import ThreadPoolExecutor
    cs=[one(i) for i in range(lo,hi)]
    with ThreadPoolExecutor(3) as ex:
        for c,rs in zip(cs,ex.map(lambda c:[a.run(b,c) for b in bs],cs)): print(c[0],*[r[0] for r in rs],rs[-1][1][:300],flush=True)
