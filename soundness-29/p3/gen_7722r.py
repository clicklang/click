exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
import random,subprocess,sys
random.seed(int(sys.argv[1])); OUT=sys.argv[2]; N=int(sys.argv[3])
H='''struct o { int *q; int v; }; struct n { struct n *nx; int v; };
void ext(int **a, int v); void sto(struct o *s, int *p); void wro(struct o *s, int v); int *idp(int *p); int *ldo(struct o *s); void wrv(struct o *s, int v); void wri(int *p, int v); struct o *mk(void); struct o *mkp(int *p); void touch(int *h); void churn(struct n *p); struct n *mkn(void); void bump(int *p);
'''
IM='''#include <stdlib.h>
void ext(int **a, int v) { **a = v; } void sto(struct o *s, int *p) { s->q = p; } void wro(struct o *s, int v) { *s->q = v; } int *idp(int *p) { return p; } int *ldo(struct o *s) { return s->q; } void wrv(struct o *s, int v) { s->v = v; } void wri(int *p, int v) { *p = v; } struct o *mk(void) { return calloc(1, sizeof(struct o)); } struct o *mkp(int *p) { struct o *r = calloc(1, sizeof(struct o)); r->q = p; return r; } void touch(int *h) { *h = 6; } void churn(struct n *p) { } struct n *mkn(void) { return 0; } void bump(int *p) { *p = 77; }
'''
SP='''resource lst(p: struct n*) { if p != 0 { owns p->nx; owns p->v; owns lst(p->nx); } }
extern void ext(int32** a, int32 v) { views *a; owns **a; ensures **a == v; }
extern void sto(struct o* s, int32* p) { owns s->q; ensures s->q == p; }
extern void wro(struct o* s, int32 v) { views s->q; owns *s->q; ensures *s->q == v; }
extern int32* idp(int32* p) { ensures result == p; }
extern int32* ldo(struct o* s) { views s->q; ensures result == s->q; }
extern void wrv(struct o* s, int32 v) { owns s->v; ensures s->v == v; }
extern void wri(int32* p, int32 v) { owns *p; ensures *p == v; }
resource cells(p: int32*, n: int32) { if n > 0 { owns *p; owns cells(p + 1, n - 1); } }
extern void touch(int32* h) { owns cells(h, 1); }
extern struct o* mkp(int32* p) { produces *result; ensures aligned(result, 8); ensures result->q == p; }
extern struct o* mk() { produces *result; ensures aligned(result, 8); }
extern struct n* mkn() { produces lst(result); }
extern void churn(struct n* p) { owns lst(p); }
extern void bump(int32* p) { owns *p; ensures *p == 77; }
'''
k=0
while k<N:
    objs=random.choice([['d'],['d','e'],['d','&s']]); vs=['x','y']; ptr=['p','r']; b=[]; val=random.sample(range(10,99),40); 
    b+=['int x = 1;','int y = 2;','int *p = &y;','int *r = &x;']+random.choice([[],['touch(h);']])
    if '&s' in objs: b+=['struct o s;','s.q = &y;','s.v = 0;']
    for o in objs:
        if o!='&s' and random.random()<.85: b+=['struct o *%s = mkp(&%s);'%(o,random.choice(vs))]
        elif o!='&s': b+=['struct o *%s = mk();'%o,random.choice(['%s->q = &x;'%o,'%s->q = &y;'%o,'sto(%s, &x);'%o,'sto(%s, &y);'%o]),'%s->v = 0;'%o]
    def F(o,f): return ('s.' if o=='&s' else o+'->')+f
    def op():
        o=random.choice(objs); v=random.choice(vs); P=random.choice(ptr); K=val.pop()
        return random.choice([F(o,'q')+' = &%s;'%v,'sto(%s, &%s);'%(o,v),'%s = idp(&%s);'%(P,v),'%s = ldo(%s);'%(P,o),'%s = %s;'%(P,F(o,'q')),'*%s = %d;'%(P,K),'wri(%s, %d);'%(P,K),'wro(%s, %d);'%(o,K),'*%s = %d;'%(F(o,'q'),K),'ext(&%s, %d);'%(P,K),'ext(&%s, %d);'%(F(o,'q'),K),F(o,'v')+' = %d;'%K,'wrv(%s, %d);'%(o,K),'wri(&%s, %d);'%(F(o,'v'),K),'wri(%s, %d);'%(F(o,'q'),K),'wri(%s, %d);'%(F(o,'q'),K),'wri(%s, %d);'%(F(o,'q'),K),'bump(%s);'%F(o,'q'),'{ struct o t9; t9 = *%s; wri(t9.q, %d); }'%('&s' if o=='&s' else o,K),'%s = %d;'%(v,K),'wri(&%s, %d);'%(v,K),'%s = &%s;'%(P,F(o,'v')),'sto(%s, &%s);'%(o,F(random.choice(objs),'v')),'if (y == 2) { %s = &%s; }'%(P,v)])
    b+=[op() for _ in range(random.randrange(3,7))]
    R=random.choice(['x','y','x','y',F(random.choice(objs),'v')])
    src=H+'int f(int *h) { %s return %s; }\n'%(' '.join(b),R)
    open('/tmp/r22.c','w').write(src+IM+'#include <stdio.h>\nint main(void){printf("%d",f(&(int){0}));}')
    if subprocess.run(['gcc','-w','-O0','-fsanitize=address,undefined','-o','/tmp/r22','/tmp/r22.c']).returncode: continue
    r=subprocess.run(['/tmp/r22'],capture_output=True,text=True)
    if r.returncode or not r.stdout.lstrip('-').isdigit(): continue
    t=int(r.stdout); import re
    others=[int(x) for x in re.findall(r'\b(\d+)\b',' '.join(b))]; others=[x for x in dict.fromkeys([1,2,0]+others) if x!=t]
    k+=1
    cfd(OUT,'T_%03d'%k,src,SP+'int32 f(int32* h) { owns cells(h, 1); ensures result == %d; }\n'%t)
    # false: disjunction of every other value is the strongest single false claim
    cfd(OUT,'F_%03d'%k,src,SP+'int32 f(int32* h) { owns cells(h, 1); ensures %s; }\n'%' or '.join('result == %d'%x for x in others))
