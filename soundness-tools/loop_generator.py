"""Random loop programs whose true behavior comes from gcc.

    B2=OTHER_CLICK GT=0 J=4 OUT=DIR python3 loop_generator.py CLICK SEED COUNT

Writes COUNT random C functions with one loop over scalars, an array, structs,
caller memory and pointers to them. It compiles and runs them with gcc in OUT,
recording every variable at each loop head. True invariants come from that
record. Each program then claims its true final value (expected to verify, when
the proof search is strong enough) and the stale values each changed variable
held before (must be refused). `BAD` marks an accepted false claim.

GT=1 makes every loop leave by `goto`. B2 names a second build to try each
accepted false claim on. This compiles and runs C it generated itself, so it
is a test harness and not something a `click` command may call.
"""
import random,subprocess,sys,os,re,concurrent.futures as F
B,SEED,N=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); R=random.Random(SEED); D=os.environ.get('OUT','w7')+f'/{SEED}'; os.makedirs(D,exist_ok=True)
LV=['x','y','w[0]','w[1]','s.a','s.b','t.a','m[0]','m[1]']; PV=['p','q','h.p','h.q','pa[0]','gp']
C=lambda:str(R.randint(2,9))
def st(d,loop):
    k=R.random()
    if not loop and R.random()<.1: return f'z = (unsigned long)&{R.choice(LV)};'
    if R.random()<.10: return R.choice([f'*((int32*)z) = {C()};',f'{R.choice(LV)} = *((int32*)z);',f'{R.choice("pq")} = (int32*)z;'])
    if R.random()<.15:
        o=R.choice(['mk','sv','se','st','rp','rd','rot','tw'])
        P=R.choice(['d->p','d->q','d->p','e->p'])
        if o=='mk': return f'd = mk(&{R.choice(LV)}, &{R.choice(LV)});'
        if o=='sv': return f'setv({P}, {C()});'
        if o=='se': return f'{R.choice(["set","ext5","sete"])}({P});'
        if o=='st': return f'*{P} = {C()};'
        if o=='rp': return f'{P} = &{R.choice(LV)};'
        if o=='rd': return f'{R.choice(LV)} = *{P};'
        if o=='rot': return f'two({P}, {R.choice(["d->q","&"+R.choice(LV)])}, {C()});'
        if o=='tw': return f'{R.choice(["set","sete"])}({P}); {R.choice(LV)} = {R.choice(LV)}; {R.choice(["ext5","setb5"])}({P});'
    if R.random()<.30:
        VV=R.choice(['vx','vy','vs']); K=R.randint(0,3)
        o=R.choice(['b','b','bw','bw','sb','eb','pp','pw','pd','spp','epp'])
        if o=='b': return f'b = {VV}; b[{K}] = {C()};'
        if o=='bw': return f'b[{K}] = {C()};'
        if o=='sb': return f'setb(b, {C()});'
        if o=='eb': return 'ext8(b);'
        if o=='pp': return f'pp = &{R.choice("pq")};'
        if o=='pw': return f'*pp = &{R.choice(LV)};'
        if o=='pd': return f'**pp = {C()};'
        if o=='spp': return f'setp(pp, &{R.choice(LV)});'
        if o=='epp': return f'extp(pp, &{R.choice(LV)});'
    if R.random()<.18:
        T=lambda:R.choice(PV+["&"+R.choice(LV)])
        o=R.choice(['v','v','vv','two','inn','swp','rd','lp','ct','gt'])
        if o=='v': return f'setv({T()}, {C()});'
        if o=='vv':
            a=T(); return f'setv({a}, {C()}); {R.choice(LV)} = {R.choice(LV)}; setv({R.choice([a,T()])}, {C()});'
        if o=='two': return f'two({T()}, {T()}, {C()});'
        if o=='inn': return f'inn({T()}, {T()});'
        if o=='swp': return f'swp({T()}, {T()});'
        if o=='rd': return f'{R.choice(LV)} = rd({T()});'
        if o=='lp' and loop and d==0: return f'for (int32 j = 0; j < 2; j++) {{ {st(2,loop)} }}'
        if o=='ct' and loop: return f'if (i == {R.randint(0,2)}) {{ {st(2,loop)} CONT }}'
        if o=='gt' and loop and GOTO: return f'if (i == {R.randint(0,2)}) {{ goto out; }}'
    if k<.14: return f'{R.choice(LV)} = {C()};'
    if k<.22: return f'{R.choice(LV)} = {R.choice(LV+["*p","*h.p","*pa[0]","*gp"])};'
    if k<.38: return f'{R.choice(["*p","*q","p[0]","*h.p","h.p[0]","*h.q","*pa[0]","*gp"])} = {R.choice([C(),R.choice(LV)])};'
    if k<.52: return f'{R.choice(PV)} = &{R.choice(LV)};'
    if k<.56: return f'{R.choice(PV)} = {R.choice(PV)};'
    if k<.66: return f'{R.choice(["set","set2","set2"])}({R.choice(PV+["&"+R.choice(LV)])});'
    if k<.70: return f'{R.choice("pq")} = {R.choice(['same','own'])}({R.choice(["p","q","&"+R.choice(LV)])});'
    if k<.74: return R.choice(['s = t;','t = s;'])
    if k<.78: return f'{R.choice("pq")} = pick(&{R.choice(LV)}, &{R.choice(LV)}, {"i == 1" if loop else R.randint(0,1)});'
    if k<.82: return f'{{ int32 v = {C()}; {st(d+1,loop) if d<2 else ";"} }}'
    if k<.95 and d<2:
        c=R.choice([f'i == {R.randint(0,2)}','i < 1','i > 0',f'{R.choice(LV)} == {C()}']) if loop else f'{R.choice(LV)} == {C()}'
        e=f' else {{ {st(d+1,loop)} }}' if R.random()<.4 else ''
        return f'if ({c}) {{ {st(d+1,loop)} }}{e}'
    if loop and d>0: return R.choice(['break;','goto out;'] if loop==2 else ['break;'])
    return f'{R.choice(LV)} = {C()};'
GOTO=int(os.environ.get('GT','0'))
def gen():
    init=[R.randint(1,9) for _ in LV]+[R.choice(['&%s','same(&%s)','own(&%s)','&%s'])%R.choice(LV) for _ in 'pq']+['&'+R.choice(LV) for _ in PV[2:]]+['&'+R.choice(LV)]+[R.choice(['vx','vy','vs']),R.choice(['b0','same8(b0)']),R.choice('pq')]+['&'+R.choice(LV) for _ in range(4)]
    pre=[st(0,0) for _ in range(R.randint(0,2))]; body=[st(0,1) for _ in range(R.randint(1,3))]; post=[]
    if GOTO and not any('goto out' in b for b in body): body.insert(R.randrange(len(body)+1),f'if (i == {R.randint(0,2)}) {{ {st(2,1)} goto out; }}')
    n=R.randint(1,3); f=R.choice(['w','f','d'])
    return init,pre,body,post,n,f,R.choice(LV)
VAL='int32 x = {0}; int32 y = {1}; int32 w[2]; w[0] = {2}; w[1] = {3}; struct sp s; s.a = {4}; s.b = {5}; struct sp t; t.a = {6}; t.b = 1; int32* p = {9}; int32* q = {10}; struct hp h; h.p = {11}; h.q = {12}; int32* pa[2]; pa[0] = {13}; gp = {14}; unsigned long z = (unsigned long){15}; void* vx = &x; void* vy = &y; void* vs = &s.b; unsigned char* b0 = {16}; unsigned char* b = {17}; int32** pp = &{18}; struct dd* d = mk({19}, {20}); struct dd* e = mk({21}, {22}); int32 i = 0;'
def src(g,tr):
    init,pre,body,post,n,f,ret=g; b=' '.join(body); H='HEAD ' if tr else ''
    lp={'w':f'while (i < {n}) {{ {H}{b} i = i + 1; }}','f':f'for (; i < {n}; i++) {{ {H}{b} }}','d':f'do {{ {H}{b} i = i + 1; }} while (i < {n});'}[f]
    lp=lp.replace('CONT','continue;' if f=='f' else 'i = i + 1; continue;')
    o='out: ' if 'goto out' in lp else ''
    return f'{VAL.format(*init)} {" ".join(pre)} {lp} {o}{"END " if tr else ""}{" ".join(post)} return {ret};'
gs=[gen() for _ in range(N)]
h='''#include <stdio.h>
#include <stdlib.h>
typedef int int32; struct sp { int32 a; int32 b; }; struct hp { int32* p; int32* q; }; int32* gp;
#define NI __attribute__((noinline))
static void setb(unsigned char* b, unsigned char v) { b[0] = v; } static void setp(int32** p, int32* v) { *p = v; } static void setv(int32* p, int32 v) { *p = v; } static void two(int32* p, int32* q, int32 v) { *p = v; *q = v + 1; } static void inn(int32* p, int32* q) { int32 a = *q; setv(p, a); setv(q, 5); } static void swp(int32* p, int32* q) { int32 a = *p; *p = *q; *q = a; } static int32 rd(int32* p) { return *p; } NI static void set(int32* p){p[0]=7;} struct dd { int32* p; int32* q; }; NI static struct dd* mk(int32*p,int32*q){struct dd*r=malloc(sizeof *r);r->p=p;r->q=q;return r;} NI static void ext5(int32*p){*p=5;} static void sete(int32* p) { set(p); } static void setb5(int32* p) { *p = 5; }  NI static void ext8(unsigned char* b){b[0]=3;} NI static unsigned char* same8(unsigned char* b){return b;} NI static void extp(int32** p, int32* v){*p=v;} NI static void set2(int32* p){p[0]=7;} NI static int32* same(int32* p){return p;} NI static int32* own(int32* p){return p;} NI static int32* pick(int32*p,int32*q,int32 c){return c?q:p;}
#define NM(z) ((z)==&x?0:(z)==&y?1:(z)==&w[0]?2:(z)==&w[1]?3:(z)==&s.a?4:(z)==&s.b?5:(z)==&t.a?6:(z)==&m[0]?7:(z)==&m[1]?8:99)
#define PR(c) printf("%s %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d %d\\n",c,i,x,y,w[0],w[1],s.a,s.b,t.a,m[0],m[1],NM(p),NM(q),NM(h.p),NM(h.q),NM(pa[0]),NM(gp),NM((int32*)z),(pp==&q),NM(d->p),NM(d->q),NM(e->p));
#define HEAD PR("H")
#define END PR("E")
'''
open(f'{D}/t.c','w').write(h+'\n'.join(f'NI static int32 f{k}(int32* m) {{ {src(g,1)} }}' for k,g in enumerate(gs))+'\nint main(void){'+''.join(f'printf("F {k} 0\\n");{{int32 mm[2]={{{gs[k][0][7]},{gs[k][0][8]}}}; printf("R %d\\n",f{k}(mm));}}' for k in range(N))+'return 0;}')
for o in ('-O0','-O2'):
    subprocess.run(['gcc','-w',o,f'{D}/t.c','-o',f'{D}/t'],check=True); r=subprocess.run([f'{D}/t'],capture_output=True,text=True).stdout
    if o=='-O0': out=r
    elif r!=out: print('O0/O2 differ')
os.remove(f'{D}/t')
T=[];cur=None
for l in out.split('\n'):
    a=l.split()
    if not a: continue
    if a[0]=='F': cur={'H':[],'E':None,'R':None}; T.append(cur)
    elif a[0]=='R': cur['R']=int(a[1])
    elif a[0]=='H': cur['H'].append(list(map(int,a[1:])))
    else: cur['E']=list(map(int,a[1:]))
EX='struct sp { int32 a; int32 b; }; struct hp { int32* p; int32* q; }; int32* gp; extern void set(int32* p); struct dd { int32* p; int32* q; }; extern struct dd* mk(int32* p, int32* q); extern void ext5(int32* p); extern void ext8(unsigned char* b); extern unsigned char* same8(unsigned char* b); extern void extp(int32** p, int32* v); static void setb(unsigned char* b, unsigned char v) { b[0] = v; } static void setp(int32** p, int32* v) { *p = v; } static void setv(int32* p, int32 v) { *p = v; } static void two(int32* p, int32* q, int32 v) { *p = v; *q = v + 1; } static void inn(int32* p, int32* q) { int32 a = *q; setv(p, a); setv(q, 5); } static void swp(int32* p, int32* q) { int32 a = *p; *p = *q; *q = a; } static int32 rd(int32* p) { return *p; } static void sete(int32* p) { set(p); } static void setb5(int32* p) { *p = 5; } static void set2(int32* p) { p[0] = 7; } extern int32* same(int32* p); extern int32* pick(int32* p, int32* q, int32 c); extern int32* own(int32* p);'
KX='extern struct dd* mk(int32* p, int32* q) { produces *result; ensures aligned(result, 8); ensures result->p == p; ensures result->q == q; } extern void ext5(int32* p) { owns p[0..1]; ensures p[0] == 5; } extern void ext8(uint8* b) { owns b[0..1]; ensures b[0] == 3u8; } extern uint8* same8(uint8* b) { ensures result == b; } extern void extp(int32** p, int32* v) { owns p[0..1]; ensures p[0] == v; } extern int32* own(int32* p) { consumes p[0..1]; produces result[0..1]; ensures result == p; ensures result[0] == old(p[0]); } extern void set(int32* p) { owns p[0..1]; ensures p[0] == 7; } extern int32* same(int32* p) { ensures result == p; } extern int32* pick(int32* p, int32* q, int32 c) { ensures c == 0 implies result == p; ensures c != 0 implies result == q; }'
runs=[]
for k,g in enumerate(gs):
    t=T[k]; init,pre,body,post,n,f,ret=g; H=list(t['H'])
    if not H or 99 in [v for r in H+[t['E']] for v in r[-11:-4]+r[-3:]]: continue
    if f!='d' and t['E'][0]==n: H=H+[t['E']]
    tab=[]
    for j,v in enumerate(LV):
        vs=[r[1+j] for r in H]
        if len(set(vs))==1: tab.append(f'invariant {v} == {vs[0]};')
        else: tab+= [f'invariant i == {r[0]} implies {v} == {r[1+j]};' for r in H]
    for j,v in enumerate(PV):
        vs=[r[10+j] for r in H]
        if len(set(vs))==1: tab.append(f'invariant {v} == &{LV[vs[0]]};')
        else: tab+=[f'invariant i == {r[0]} implies {v} == &{LV[r[10+j]]};' for r in H]
    for nm,j in (('d->p',18),('d->q',19),('e->p',20)):
        vs=[r[j] for r in H]
        if len(set(vs))==1: tab.append(f'invariant {nm} == &{LV[vs[0]]};')
        else: tab+=[f'invariant i == {r[0]} implies {nm} == &{LV[r[j]]};' for r in H]
    vs=[r[17] for r in H]
    if len(set(vs))==1: tab.append(f'invariant pp == &{"pq"[vs[0]]};')
    else: tab+=[f'invariant i == {r[0]} implies pp == &{"pq"[r[17]]};' for r in H]
    vs=[r[16] for r in H]
    if len(set(vs))==1: tab.append(f'invariant z == (address({LV[vs[0]]}) as uint64);' if 0 else '')
    bd=f'invariant 0 <= i and i {"<" if f=="d" else "<="} {n}; decreases {n} - i;'
    ptr=' '.join(z for z in tab if re.search(r'(implies|invariant) (p|q|pp|d->p|d->q|e->p|h.p|h.q|pa\[0\]|gp) ==',z))
    cl=[]; ch=[j for j in range(len(LV)) if t['E'][1+j]!=t['H'][0][1+j]]
    for j in ch or [LV.index(ret)]: cl.append((t['E'][1+j],' '.join(tab),'tab',True,LV[j]))
    for j in ch:
        V=LV[j]; F0=t['E'][1+j]
        for v in {r[1+j] for r in t['H']}-{F0}:
            cl+=[(v,ptr,'ptr',False,V),(v,'','no',False,V),(v,' '.join(tab),'tab',False,V)]
        v=t['H'][0][1+j]; cl+=[(v,f'invariant {V} == {v}; '+ptr,'inip',False,V),(v,f'invariant {V} == {v};','init',False,V)]
    for m,(v,iv,nm,tru,V) in enumerate(cl):
        P=f'{D}/{k}.{m}.{nm}.md'; g=g[:-1]+(V,)
        open(P,'w').write(f'# t\n```c filename=g.c\n{EX}\nint32 f(int32* m) {{ {src(g,0)} }}\n```\n```click\nverifying "g.c";\n{KX}\nint32 f(int32* m) {{ owns gp; owns m[0..2]; requires m[0] == {init[7]}; requires m[1] == {init[8]}; ensures result == {v}; }} by {{ step_until(loop(0).entry); loop {{ {iv} {bd} }} step_until(function.exit); close(); }}\n```\n'); runs.append((P,tru,nm))
if GOTO: runs=[r for r in runs if 'goto out' in open(r[0]).read()]
print(len(gs),'programs',len(runs),'runs',flush=True)
def go(r):
    try: q=subprocess.run([B,'verify',r[0]],capture_output=True,text=True,timeout=60)
    except subprocess.TimeoutExpired: return r,'TO',''
    return r,q.returncode,' '.join((q.stdout+q.stderr).split('\n')[1:5])[:230]
from collections import Counter
c=Counter()
with F.ThreadPoolExecutor(int(os.environ.get('J','2'))) as ex,open(f'{D}.res','w') as o:
    for (P,tru,nm),rc,m in ex.map(go,runs):
        c[(rc,tru,nm)]+=1; print(rc,'T' if tru else 'F',P,m,sep='\t',file=o,flush=True)
        if rc==0 and not tru:
            B2=os.environ.get('B2'); print('BAD',P,'second build:',subprocess.run([B2,'verify',P],capture_output=True).returncode if B2 else '-',flush=True)
        elif tru and rc==0: os.rename(P,P[:-3]+".ok")
        elif rc!=0 or tru:
            if not (rc!=0 and tru): os.remove(P)
print(sorted(c.items(),key=str))
