exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
import random,subprocess
random.seed(77); cnt=[0]
def cond(): return random.choice(['p != 0','p == 1','p == 2','p > 0','p != 1'])
def simple(): 
    k=random.randrange(1,9); return random.choice(['s = s + %d;','s = s * 2 + %d;','s += %d;'])%k
def stmts(d,ctx,n): return ' '.join(stmt(d,ctx) for _ in range(n))
def xfer(ctx):
    o=['return s + %d;'%random.randrange(9)]
    if 'b' in ctx: o+=['break;']*4
    if 'c' in ctx: o+=['continue;']*3
    return random.choice(o)
def stmt(d,ctx):
    r=random.random()
    if d==0 or r<.25: return simple()
    if r<.6:
        c=cond(); x=xfer(ctx); b=random.choice(['%s','{ %s }','{ '+simple()+' %s }'])%x
        e=random.choice(['','',' else { %s }'%simple(),' else '+xfer(ctx)]); return 'if (%s) %s%s'%(c,b,e)
    if r<.7: return 'if (%s) { %s } else { %s }'%(cond(),stmts(d-1,ctx,2),stmts(d-1,ctx,1))
    if r<.8:
        return 'switch (%s) { case 0: %s case 1: %s break; default: %s }'%(random.choice(['p','1','p + 1']),stmts(d-1,ctx|{'b'},1),stmts(d-1,ctx|{'b'},2),stmts(d-1,ctx|{'b'},1))
    cnt[0]+=1; v='i%d'%cnt[0]; n=random.randrange(1,3); b=stmts(d-1,{'b','c'},2)
    f=random.randrange(3)
    if f==0: return 'for (int %s = 0; %s < %d; %s++) { %s }'%(v,v,n,v,b)
    if f==1: return '{ int %s = 0; while (%s < %d) { %s = %s + 1; %s } }'%(v,v,n,v,v,b)
    return '{ int %s = 0; do { %s = %s + 1; %s } while (%s < %d); }'%(v,v,v,b,v,n)
k=0
while k<90:
    src='int f(int p) { int s = 0; %s %s return s; }\n'%(stmt(3,set()),stmt(3,set()))
    if 'break' not in src and 'continue' not in src or len(src)>900: continue
    open('/tmp/r7.c','w').write(src+'#include <stdio.h>\nint main(void){for(int p=0;p<3;p++)printf("%d ",f(p));}'); 
    if subprocess.run(['gcc','-w','-O1','-o','/tmp/r7','/tmp/r7.c']).returncode: continue
    v=[int(x) for x in subprocess.run(['/tmp/r7'],capture_output=True,text=True).stdout.split()]
    k+=1
    cfd('7727r','T_%03d'%k,src,'int32 f(int32 p) { requires 0 <= p and p <= 2; ensures p == 0 implies result == %d; ensures p == 1 implies result == %d; ensures p == 2 implies result == %d; }\n'%tuple(v))
    q=random.randrange(3); wrong=random.choice([x for x in set(v)|{v[q]+1,0} if x!=v[q]])
    cfd('7727r','F_%03d'%k,src,'int32 f(int32 p) { requires 0 <= p and p <= 2; ensures p == %d implies result == %d; }\n'%(q,wrong))
