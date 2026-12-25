import sys,os,re
sys.path.insert(0,os.environ['S']+'/p19'); import subprocess
from concurrent.futures import ThreadPoolExecutor
S=os.environ['S']; C=[]
T='#include <stdlib.h>\n#include <string.h>\nstruct q { int a; int b; };\nstruct big { int a[4]; };\nstruct one { int a; };\nstruct ch { char c[3]; };\nstruct nest { int h; struct q in; int t; };\nstruct arr { struct q v[2]; int t; };\nstruct l { long x; };\n'
I='struct q s; s.a = 7; s.b = 7; '
def P(n,c,k): C.append((n,T+c,k))
def L(n,b,pre='',en='result == 1',sig='void',ks='',res='',top=''): P(n,top+f'int f({sig}) {{ {pre}{b} }}\n',f'int32 f({ks}) {{ {res} ensures {en}; }}\n')
N='int b = 1; '
for t,o,z,ok in (('int','int x = 1;','&x',0),('int2','int x[2]; x[0] = 1; x[1] = 1;','x',1),('int3e','int x[3]; x[0] = 1; x[1] = 1; x[2] = 1;','x + 1',1),('int3p','int x[3]; x[0] = 1; x[1] = 1; x[2] = 1;','x + 2',0),('int3n','int x[3]; x[0] = 1; x[1] = 1; x[2] = 1;','x + 3',0),('ch','char x[8]; memset(x, 1, 8);','x',1),('ch7','char x[7]; memset(x, 1, 7);','x',0),('ch4','char x[12]; memset(x, 1, 12);','x + 4',1),('ch5','char x[12]; memset(x, 1, 12);','x + 5',0),('one','struct one x; x.a = 1;','&x',0),('long','long x = 1;','&x',1),('nesti','struct nest x; x.h = 1; x.in.a = 1; x.in.b = 1; x.t = 1;','&x.in',1),('nestt','struct nest x; x.h = 1; x.in.a = 1; x.in.b = 1; x.t = 1;','&x.t',0),('neste','struct nest x; x.h = 1; x.in.a = 1; x.in.b = 1; x.t = 1;','&x.in + 1',0),('arre','struct arr x; x.v[0].a = 1; x.v[0].b = 1; x.v[1].a = 1; x.v[1].b = 1; x.t = 1;','x.v + 2',0),('arr1','struct arr x; x.v[0].a = 1; x.v[0].b = 1; x.v[1].a = 1; x.v[1].b = 1; x.t = 1;','x.v + 1',1),('q1','struct q x[1]; x[0].a = 1; x[0].b = 1;','x + 1',0),('q0','struct q x[1]; x[0].a = 1; x[0].b = 1;','x',1)):
    l='T' if ok else 'F'; p=f'((struct q *)(void *)({z}))'
    L(f'{l}_w_{t}',f'*{p} = s; return b;',N+o+' '+I); L(f'{l}_r_{t}',f'struct q r = *{p}; return b;',N+o+' '); L(f'{l}_ra_{t}',f'struct q r; r = *{p}; return b;',N+o+' '); L(f'{l}_v_{t}',f'struct q *p = {p}; *p = s; return b;',N+o+' '+I); L(f'{l}_x_{t}',f'struct q *p = {p}; *p = *p; return b;',N+o+' ')
    L(f'{l}_ca_{t}',f'return use(*{p});',N+o+' ',top='int use(struct q s) { return 1; }\n'); C[-1]=(C[-1][0],C[-1][1],'int32 use(struct q s) { ensures result == 1; }\n'+C[-1][2])
    L(f'{l}_mk_{t}',f'*{p} = mk(); return b;',N+o+' ',top='struct q mk(void) { struct q s; s.a = 7; s.b = 7; return s; }\n'); C[-1]=(C[-1][0],C[-1][1],'struct q mk() { ensures result.a == 7; }\n'+C[-1][2])
    L(f'{l}_h_{t}',f'put({p}); return b;',N+o+' ',top='void put(struct q *p) { struct q s; s.a = 7; s.b = 7; *p = s; }\n'); C[-1]=(C[-1][0],C[-1][1],'void put(struct q* p) { owns uninitialized(*p); }\n'+C[-1][2])
    L(f'{l}_fw_{t}',f'{p}->b = 7; return b;',N+o+' ')
    L(f'{l}_if_{t}',f'if (c) {{ *{p} = s; }} return b;',N+o+' '+I,sig='int c',ks='int32 c'); L(f'{l}_sel_{t}',f'struct q u; struct q *p = &u; if (c) {{ p = {p}; }} *p = s; return b;',N+o+' '+I,sig='int c',ks='int32 c')
    L(f'{l}_lp_{t}',f'int i = 0; while (i < 2) {{ *{p} = s; i = i + 1; }} return b;',N+o+' '+I); C[-1]=(C[-1][0],C[-1][1],C[-1][2].rstrip('\n')+' by { step_until(loop(0).entry); loop { invariant 0 <= i and i <= 2; invariant b == 1; decreases 2 - i; } step_until(function.exit); close(); }\n')
# globals beside each other, owned ranges, heap
for t,g,res,z,ok in (('g1','int g; int h;','owns g; owns h;','&g',0),('g2','int g[2]; int h;','owns g[0..2]; owns h;','g',1),('g2e','int g[3]; int h;','owns g[0..3]; owns h;','g + 2',0),('g2p','int g[3];','owns g[1..3];','g + 1',1),('g2m','int g[3];','owns g[1..2];','g + 1',0)):
    l='T' if ok else 'F'; p=f'((struct q *)(void *)({z}))'; L(f'{l}_gw_{t}',f'*{p} = s; return 1;',I,top=g+'\n',res=res); L(f'{l}_gr_{t}',f'struct q r = *{p}; return 1;',top=g+'\n',res=res.replace('owns','views')); L(f'{l}_grs_{t}',f'*{p} = *{p}; return 1;',top=g+'\n',res=res)
for t,res,e,ok in (('in','requires 0 <= i and i < n; owns p[0..n];','i',1),('end','requires 0 <= i and i <= n; owns p[0..n];','i',0),('last','requires 1 <= n; owns p[0..n];','n - 1',1),('n','requires 0 <= n; owns p[0..n];','n',0),('neg','requires 0 <= n; requires 0 - 1 <= i and i < n; owns p[0..n];','i',0),('sum','requires 0 <= i and 0 <= n and i <= 5; requires n == 8; owns p[0..n];','i + 2',1),('sum2','requires 0 <= i and i <= 6; requires n == 8; owns p[0..n];','i + 2',0),('sub','requires 0 <= i and i < n; owns p[0..n];','n - i',0),('sub1','requires 0 <= i and i < n; owns p[0..n];','(n - i - 1)',1),('part','requires 0 <= i and i < n; owns p[1..n];','i',0),('one','requires i == 0; owns *p;','i',1),('one1','requires i == 1; owns *p;','i',0)):
    l='T' if ok else 'F'; L(f'{l}_pw_{t}',f'*(p + {e}) = s; return 1;',I,sig='struct q *p, int n, int i',ks='struct q* p, int32 n, int32 i',res=res); L(f'{l}_pr_{t}',f'struct q r = *(p + {e}); return 1;',sig='struct q *p, int n, int i',ks='struct q* p, int32 n, int32 i',res=res.replace('owns','views')); L(f'{l}_pf_{t}',f'(p + {e})->b = 3; return 1;',sig='struct q *p, int n, int i',ks='struct q* p, int32 n, int32 i',res=res)
for t,sz,e,ok in (('8','8','0',1),('4','4','0',0),('12','12','1',0),('16','16','1',1),('n','m * sizeof(struct q)','m',0),('n1','m * sizeof(struct q)','m - 1',1),('nb','m * 4','0',0),('nb2','m * 8','(m - 1)',1),('nb3','m * 8 - 4','(m - 1)',0)):
    l='T' if ok else 'F'
    for q,b in (('w',f'*(p + {e}) = s;'),('r',f'*(p + {e}) = s; struct q r = *(p + {e});'),('v',f'struct q *z = p + {e}; *z = s;')): L(f'{l}_m{q}_{t}',f'struct q *p = malloc({sz}); if (p == 0) {{ return 1; }} {b} free(p); return 1;',I,sig='int m',ks='int32 m',res='requires 1 <= m and m <= 9;')
# truncated values: comparisons, bounds, branches
def V(n,sig,ks,b,res,en='0 == 0',top=''): P(n,top+f'int f({sig}) {{ {b} }}\n',f'int32 f({ks}) {{ {res} ensures {en}; }}\n')
for t,ty,kt,lo,hi in (('i','int','int32','0 - 2147483647','2147483647'),('u','unsigned','uint32','0','4294967295'),('l','long','int64','0 - 9223372036854775807','9223372036854775807'),('ul','unsigned long','uint64','0','18446744073709551615')):
    for c,mx,m2 in (('signed char',127,128),('short',32767,32768)):
        k=c.replace(' ','')
        V(f'T_c_{t}{k}',f'{ty} i',f'{kt} i',f'return ({c})i;',f'requires 0 <= i and i <= {mx};','0 <= result'); V(f'F_c_{t}{k}',f'{ty} i',f'{kt} i',f'return ({c})i;',f'requires 0 <= i and i <= {m2};','0 <= result'); V(f'F_ce_{t}{k}',f'{ty} i',f'{kt} i',f'return ({c})i;',f'requires i == {m2};',f'result == {m2}'); V(f'T_ce_{t}{k}',f'{ty} i',f'{kt} i',f'return ({c})i;',f'requires i == {m2};',f'result == 0 - {m2}')
        V(f'F_cw_{t}{k}',f'{ty} i',f'{kt} i',f'return ({c})i;',f'requires {2*m2} <= i and i <= {2*m2+m2};','0 <= result'); V(f'T_cw_{t}{k}',f'{ty} i',f'{kt} i',f'return ({c})i;',f'requires {2*m2} <= i and i < {2*m2+m2};',f'0 <= result and result <= {mx}')
        V(f'F_cs_{t}{k}',f'{ty} i',f'{kt} i',f'int a[4]; a[({c})i] = 1; return 0;',f'requires {2*m2} <= i and i <= {2*m2+4};'); V(f'F_cn_{t}{k}',f'{ty} i',f'{kt} i',f'int a[4]; a[({c})i] = 1; return 0;',f'requires {2*m2-1} <= i and i <= {2*m2+3};'); V(f'T_cs_{t}{k}',f'{ty} i',f'{kt} i',f'int a[4]; a[({c})i] = 1; return 0;',f'requires {2*m2} <= i and i <= {2*m2+3};')
        V(f'F_cb_{t}{k}',f'{ty} i',f'{kt} i',f'{c} x = ({c})i; if (x < 0) {{ return 0; }} return 1;',f'requires 0 <= i and i <= {m2};','result == 1'); V(f'F_cd_{t}{k}',f'{ty} i, {ty} j',f'{kt} i, {kt} j',f'if (({c})i < ({c})j) {{ return 1; }} return 0;','requires i < j;','result == 1'); V(f'F_cq_{t}{k}',f'{ty} i, {ty} j',f'{kt} i, {kt} j',f'if (({c})i == ({c})j) {{ return 1; }} return 0;','requires i != j;','result == 0'); V(f'T_cq_{t}{k}',f'{ty} i, {ty} j',f'{kt} i, {kt} j',f'if (({c})i == ({c})j) {{ return 1; }} return 0;','requires i == j;','result == 1')
        V(f'F_z_{t}{k}',f'{ty} i',f'{kt} i',f'return ({c})i;','','0 == 1'); V(f'F_zz_{t}{k}',f'{ty} i',f'{kt} i',f'long x = (long)({c})i; if (x > {mx-1}) {{ return 1; }} return 0;',f'requires {mx-3} <= i and i <= {mx+3};','result == 0')
def run(b,c):
    n,s,k=c; d=f'{S}/p20/run/{b}'; os.makedirs(d,exist_ok=True); f=f'{d}/{n}.md'; open(f,'w').write(f'# x\n```c filename=t.c\n{s}```\n```click\nverifying "t.c";\n{k}```\n```expect\npass\n```\n')
    try: p=subprocess.run([f'{S}/bin/click-{b}','verify',f],capture_output=True,text=True,timeout=90)
    except subprocess.TimeoutExpired: return 'TIME',''
    o=re.sub(r'\s*\n\s*',' | ',p.stdout+p.stderr); return ('ok' if p.returncode==0 else 'INT' if 'internal error' in o or 'panicked' in o else 'REF'),o
if __name__=='__main__':
    bs=sys.argv[1].split(','); rx=re.compile(sys.argv[2] if len(sys.argv)>2 else ''); assert len({c[0] for c in C})==len(C)
    cs=[c for c in C if rx.search(c[0])]; print(len(cs))
    with ThreadPoolExecutor(int(os.environ.get('J','3'))) as ex:
        for c,rs in zip(cs,ex.map(lambda c:[run(b,c) for b in bs],cs)): print(c[0],*[r[0] for r in rs],rs[-1][1][:330] if rs[-1][0]!='ok' else '',flush=True)
