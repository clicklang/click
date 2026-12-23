# A scalar local has a remembered value and a memory cell. Every way to learn "this pointer is &x" times every way
# to write through it twice; the claims are the first write, the original value, and "x differs from *(&x)".
# CLICK. A line starting HIT is a false claim accepted; "true5 0" means the right value is proved.
# Stored directly / through a fact / other targets (struct field, array element, global, parameter) are separate tables.
import sys,os
import subprocess
def run(l,c,s):
    open('b.c','w').write(c); open('b.click','w').write('verifying "b.c";\n'+s+'\n')
    q=subprocess.run([CL,'verify','b.click'],capture_output=True,text=True,timeout=60); return q.returncode,' '.join((q.stdout+q.stderr).split())
H='struct bx { int *p; int v; };\nint *gp; int g; struct bx gb;\nvoid s7(int *a); void s5(int *a); void any(int *a); void set2(int **a); void nop(void); int rd(int *a);\nvoid sg(void);\nstatic void i7(int *a) { *a = 7; }\nstatic void i5(int *a) { *a = 5; }\n'
E='extern void s7(int *a) { owns *a; ensures *a == 7; }\nextern void s5(int *a) { owns *a; ensures *a == 5; }\nextern int rd(int *a) { views *a; ensures result == *a; }\nextern void any(int *a) { owns *a; }\n'
RT={ # name:(params, spec params, clauses, setup, pointer expr)
'param pp':('int **pp','int **pp','owns *pp;','*pp = &x;','*pp'),
'param s':('struct bx *d','struct bx *d','owns *d;','d->p = &x;','d->p'),
'global ptr':('void','','owns gp;','gp = &x;','gp'),
'global struct':('void','','owns gb;','gb.p = &x;','gb.p'),
'local ptr':('void','','','int *q = &x;','q'),
'local struct':('void','','','struct bx b; b.p = &x; b.v = 1;','b.p'),
'local pp':('void','','','int *q = &x; int **pp = &q;','*pp'),
'local arr':('void','','','int *q[2]; q[0] = &x; q[1] = &x;','q[1]'),
'arr var':('int i','int i','requires 0 <= i and i <= 1;','int *q[2]; q[0] = &x; q[1] = &x;','q[i]'),
'struct ptr':('void','','','struct bx b; b.p = &x; b.v = 1; struct bx *d = &b;','d->p'),
}
W={'call':('s7(%s);','s5(%s);'),'inline':('i7(%s);','i5(%s);'),'store':('*(%s) = 7;','*(%s) = 5;'),'call,store':('s7(%s);','*(%s) = 5;'),'store,call':('*(%s) = 7;','s5(%s);'),'call,inline':('s7(%s);','i5(%s);'),'inline,call':('i7(%s);','s5(%s);'),'any,call':('any(%s);','s5(%s);'),
 'x,call':('x = 7; %.0s','s5(%s);'),'&x,call':('s7(&x); %.0s','s5(%s);'),'call,x':('s7(%s);','x = 5; %.0s'),'rd between':('s7(%s); int z = rd(%s);','s5(%s);'),'if':('if (x == 2) { s7(%s); }','s5(%s);')}
CL=sys.argv[1]; os.makedirs('aliases',exist_ok=True); os.chdir('aliases')
CL=CL if os.path.isabs(CL) or '/' not in CL else os.path.join('..',CL)
print('== stored directly')
tot={}
for t,sz in (('int',''),):
  for rn,(p,sp,cl,su,e) in RT.items():
    for wn,(a,b) in W.items():
        a=a%((e,)*a.count('%s')) if a.count('%s') else a%e; b=b%e if '%' in b else b
        o=[]
        for claim,ret in (('result == 7','x'),('result == 5','x'),('result == 0','x == *(%s)'%e),('result == 2','x'),('result == 0','x == *(&x)')):
            c=H+f'int f({p}) {{ int x = 2; {su} {a} {b} return {ret}; }}'
            k=E+f'int f({sp}) {{ {cl} ensures {claim}; }}'
            rc,m=run('',c,k); o.append(rc)
        bad=o[0]==0 or o[2]==0 or o[3]==0 or o[4]==0
        print('HIT ' if bad else '    ',f'{rn:14}{wn:12}','stale7 %d true5 %d x!=*p %d old2 %d x!=*&x %d'%tuple(o), m[:120] if bad or o[1] else '',flush=True)
print('== known through a fact')
H+='void link(struct bx *b, int *p); void setp(int **a, int *p); int *id(int *p); struct bx mkv(int *p) { struct bx b; b.p = p; b.v = 1; return b; } int **mk2(int *p); struct bx *mk(int *p); void setg(int *p); void cpb(struct bx *a, struct bx *b);\n'
E+="""extern void link(struct bx *b, int *p) { owns *b; ensures b->p == p; }
extern void setp(int **a, int *p) { owns *a; ensures *a == p; }
extern int *id(int *p) { ensures result == p; }
struct bx mkv(int *p) { ensures result.p == p; }
extern int **mk2(int *p) { produces *result; ensures aligned(result, 8); ensures *result == p; }
extern struct bx *mk(int *p) { produces *result; ensures aligned(result, 8); ensures result->p == p; }
extern void setg(int *p) { owns gp; ensures gp == p; }
extern void cpb(struct bx *a, struct bx *b) { owns *a; views *b; ensures a->p == old(b->p); }
"""
RT={
'link param':('struct bx *d','struct bx *d','owns *d;','link(d, &x);','d->p'),
'link local':('void','','','struct bx b; b.p = 0; b.v = 1; link(&b, &x);','b.p'),
'setp local':('void','','','int *q = 0; setp(&q, &x);','q'),
'setp param':('int **pp','int **pp','owns *pp;','setp(pp, &x);','*pp'),
'setg':('void','','owns gp;','setg(&x);','gp'),
'id':('void','','','int *q = id(&x);','q'),
'mkv':('void','','','struct bx b = mkv(&x);','b.p'),
'mk2':('void','','','int **d = mk2(&x);','*d'),
'mk':('void','','','struct bx *d = mk(&x);','d->p'),
'mk copy':('void','','','struct bx *d = mk(&x); struct bx b; b.p = d->p; b.v = 1;','b.p'),
'mk cpb':('void','','','struct bx *d = mk(&x); struct bx b; b.p = 0; b.v = 1; cpb(&b, d);','b.p'),
'mk id':('void','','','struct bx *d = mk(&x); int *q = id(d->p);','q'),
'mk store':('int **pp','int **pp','owns *pp;','struct bx *d = mk(&x); *pp = d->p;','*pp'),
}
tot={}
for t,sz in (('int',''),):
  for rn,(p,sp,cl,su,e) in RT.items():
    for wn,(a,b) in W.items():
        a=a%((e,)*a.count('%s')) if a.count('%s') else a%e; b=b%e if '%' in b else b
        o=[]
        for claim,ret in (('result == 7','x'),('result == 5','x'),('result == 0','x == *(%s)'%e),('result == 2','x'),('result == 0','x == *(&x)')):
            c=H+f'int f({p}) {{ int x = 2; {su} {a} {b} return {ret}; }}'
            k=E+f'int f({sp}) {{ {cl} ensures {claim}; }}'
            rc,m=run('',c,k); o.append(rc)
        bad=o[0]==0 or o[2]==0 or o[3]==0 or o[4]==0
        print('HIT ' if bad else '    ',f'{rn:14}{wn:12}','stale7 %d true5 %d x!=*p %d old2 %d x!=*&x %d'%tuple(o), m[:120] if bad or o[1] else '',flush=True)
print('== other targets')
T={'param x':('int x','int x','x = 2;','x'),'struct field':('','','struct bx y; y.v = 2; y.p = 0;','y.v'),'array elem':('','','int a[2]; a[0] = 0; a[1] = 2;','a[1]'),'static':('','','static int x; x = 2;','x'),'global':('','','g = 2;','g'),'block local':('','','int x; x = 2;','x')}
RR={k:RT[k] for k in ('setp local','link local','mk')}; WW={k:W[k] for k in ('call','inline','call,inline','&x,call')}
for tn,(tp,tsp,tsu,L) in T.items():
  for rn,(p,sp,cl,su,e) in RR.items():
    for wn,(a,b) in WW.items():
        a=a%((e,)*a.count('%s')) if a.count('%s') else a%e; b=b%e; o=[]
        su2=su.replace('&x','&'+L); a=a.replace('&x','&'+L)
        for claim,ret in (('result == 7',L),('result == 5',L),('result == 2',L),('result == 0',f'{L} == *(&{L})')):
            rc,m=run('',H+f'int f({tp or "void"}) {{ {tsu} {su2} {a} {b} return {ret}; }}',E+f'int f({tsp}) {{ {"owns g;" if tn=="global" else ""} ensures {claim}; }}'); o.append(rc)
        print('HIT ' if 0 in (o[0],o[2],o[3]) else '    ',f'{tn:13}{rn:11}{wn:12}','stale7 %d true5 %d old2 %d x!=*&x %d'%tuple(o),m[:150] if all(o) else '',flush=True)
