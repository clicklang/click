import os; os.environ['FORMS']='1'
import random,sys,hh
from a2 import IT,val,c as cc,ev,conv,rng
R=random
SM=['int32','uint32','int64','uint64','int8','uint8','int16','uint16']
def T(): return R.choice(SM[:4]+SM)
def prom(t): return t if IT[t][0]>=32 else 'int32'
def usual(a,b):
    a,b=prom(a),prom(b); (x,s),(y,q)=IT[a],IT[b]
    if x!=y: return a if x>y else b
    return b if s else a
def ex(env,d):
    if d<=0 or R.random()<.25:
        if R.random()<.75: n=R.choice(list(env)); return n,env[n]
        t=R.choice(SM[:4]); return cc(t,val(t)),t
    k=R.random()
    if k<.55:
        o=R.choice(['+','-','*','&','|','^','/','%']); a,t=ex(env,d-1); b,u=ex(env,d-1); return f'({a} {o} {b})',usual(t,u)
    if k<.7: o=R.choice(['<<','>>']); a,t=ex(env,d-1); b,u=ex(env,d-1); return f'({a} {o} {b})',prom(t)
    if k<.88: a,t=ex(env,d-1); w=T(); return f'({a} as {w})',w
    if k<.94: a,t=ex(env,d-1); return R.choice(['(-%s)','(~%s)'])%a,prom(t)
    g=gu(env,0); a,t=ex(env,d-1); return f'(if {g} {{ {a} }} else {{ ({ex(env,d-1)[0]} as {t}) }})',t
def gu(env,d):
    a,t=ex(env,d); b,u=ex(env,d); return f'{a} {R.choice(["==","!=","<","<=",">",">="])} {b}'
def case():
    env={n:T() for n in ('x','y')}; vs={n:(t,cc(t,val(t))) for n,t in env.items()}; k=R.random(); d=R.choice([1,2,2])
    if k<.45: P=gu(env,d)
    elif k<.6: e,t=ex(env,d); w=T(); P=f'({e} as {w}) == {cc(w,val(w))}'
    elif k<.7: P=f'defined({ex(env,d)[0]})'
    elif k<.8: P=f'to_integer({ex(env,d)[0]}) {R.choice(["==","<"])} to_integer({ex(env,1)[0]})'
    elif k<.9: P=f'({gu(env,1)}) {R.choice(["and","or","implies"])} ({gu(env,1)})'
    else: P=f'(let s = {ex(env,d)[0]}; s) {R.choice(["==","<"])} {ex(env,1)[0]}'
    return ('',P,vs)
if __name__=='__main__':
    R.seed(int(sys.argv[1])); hh.main([case() for _ in range(int(sys.argv[2]))])
