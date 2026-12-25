from h import *
import random; N=600
R=random
IT={'int8':(8,1),'uint8':(8,0),'int16':(16,1),'uint16':(16,0),'int32':(32,1),'uint32':(32,0),'int64':(64,1),'uint64':(64,0),'int128':(128,1),'uint128':(128,0)}
def rng(t):
    b,s=IT[t]; return (-(1<<b-1),(1<<b-1)-1) if s else (0,(1<<b)-1)
def val(t):
    lo,hi=rng(t); b=IT[t][0]
    return R.choice([v for v in (0,0,1,1,-1,-1,2,3,7,b-1,b,b+1,lo,lo+1,hi,hi-1,hi//2,-2,31,32,33,63,64,127,128,255,256) if lo<=v<=hi])
def c(t,v):
    if t=='Integer': return f'({v} : Integer)' 
    if t in('int8','uint8','int16','uint16'): return f'({c("int32",v)} as {t})'
    return f'({v} : {t})'
AR=['+','-','*','/','%','&','|','^']
def conv(v,t): 
    lo,hi=rng(t); return (v-lo)%(hi-lo+1)+lo
def ev(op,a,b):
    import math
    try:
        if op in('/','%'):
            if b==0: return 0
            q=abs(a)//abs(b); q=q if (a<0)==(b<0) else -q
            return q if op=='/' else a-q*b
        if op=='<<': return a<<b if 0<=b<200 else 0
        if op=='>>': return a>>b if 0<=b<200 else 0
        return {'+':a+b,'-':a-b,'*':a*b,'&':a&b,'|':a|b,'^':a^b}[op]
    except Exception: return 0
def case():
    t=R.choice(list(IT)); u=t if t[-3:]=='128' or R.random()<.6 else R.choice(list(IT)[:8]); a,b=val(t),val(u); op=R.choice(AR+['<<','>>','<<','>>','/','%'])
    V={'x':(t,c(t,a)),'y':(u,c(u,b))}; e=f'(x {op} y)'
    k=R.random()
    if k<.2: return ('',f'defined{e}',V)
    r=ev(op,a,b); w=R.choice(list(IT)); 
    if k<.45:
        rt=R.choice([t,u,'int32','uint32','uint64']); return ('',f'{e} == {c(rt,conv(R.choice([r,r,r,0,a,r+1,-r]),rt))}',V)
    if k<.6: return ('',f'({e} as {w}) == {c(w,conv(R.choice([r,r,r+1,0]),w))}',V)
    if k<.75: return ('',f'x {R.choice(["<","<=","==","!=",">",">="])} y',V)
    if k<.85: return ('',f'to_integer({e}) {R.choice(["==","<","<="])} {R.choice([r,conv(r,t),0])}',V)
    if k<.93: return ('',f'{e} {R.choice(["<","<="])} {c("int32",0)}',V)
    return ('',f'((x as {w}) {R.choice(["==","<"])} y)',V)
if __name__=='__main__': main([case() for _ in range(N)])
