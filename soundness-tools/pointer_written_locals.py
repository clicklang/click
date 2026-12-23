"""Compact random programs: int locals written through pointers that only a call's contract, or a loaded cell, identifies.
    B2=OTHER J=4 OUT=DIR python3 pointer_written_locals.py CLICK SEED COUNT   (see loop_generator.py)"""
import random,subprocess,sys,os,concurrent.futures as F
from collections import Counter
B,SEED,N=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); R=random.Random(SEED); D=os.environ.get('OUT','w8')+f'/{SEED}'; os.makedirs(D,exist_ok=True)
LV=['x','y','s.a']; PV=['d->p','d->q','e->p','q','g->in->p']
C=lambda:str(R.randint(2,9)); A=lambda:'&'+R.choice(LV); P=lambda:R.choice(PV+['d->p','d->p'])
def st(d=0,loop=0):
    o=R.choice('ext ext ext inl inl sete sete dir dir var var cp rd rep q two swp if per mk'.split())
    if o=='ext': return f'{R.choice(["ext7","ext5"])}({P()});'
    if o=='per': return f'perm({P()}, {A()}, {C()});'
    if o=='inl': return f'setv({P()}, {C()});'
    if o=='sete': return f'{R.choice(["sete","sete2"])}({P()});'
    if o=='dir': return f'*{P()} = {C()};'
    if o=='var': return f'{R.choice(LV)} = {C()};'
    if o=='cp': return f'{R.choice(LV)} = {R.choice(LV)};'
    if o=='rd': return f'{R.choice(LV)} = {R.choice(["*"+P(),"rd("+P()+")"])};'
    if o=='rep': return f'{R.choice(["d->p","d->q","e->p"])} = {A()};'
    if o=='q': return f'q = {R.choice(["d->p","d->q","e->p","same(q)",A()])};'
    if o=='two': return f'two({P()}, {P()}, {C()});'
    if o=='swp': return f'swp({P()}, {A()});'
    if o=='mk': return f'{R.choice("de")} = mk({A()}, {A()});'
    if d: return f'{R.choice(LV)} = {C()};'
    return f'if ({R.choice(["n == 0","n == 1"]+(["i == 0","i == 1"] if loop else []))}) {{ {st(1,loop)} }} else {{ {st(1,loop)} }}'
def gen():
    loop=R.random()<.4
    return [R.randint(1,9) for _ in LV],[A() for _ in range(5)],[st() for _ in range(R.randint(0,2) if loop else R.randint(1,5))],[st(0,1) for _ in range(R.randint(1,3))] if loop else [],R.randint(1,2),R.randint(0,1)
def src(g,tr,ret):
    v,a,pre,body,n,k=g
    s=f'int32 x = {v[0]}; int32 y = {v[1]}; struct sp s; s.a = {v[2]}; s.b = 1; struct dd* d = mk({a[0]}, {a[1]}); struct dd* e = mk({a[2]}, {a[3]}); struct gg* g = mk2(e); int32* q = {a[4]}; {" ".join(pre)} '
    if body: s+=f'int32 i = 0; while (i < {n}) {{ {"HEAD " if tr else ""}{" ".join(body)} i = i + 1; }} {"HEAD " if tr else ""}'
    return s+('int32 i = 9; END return 0;' if tr and not body else 'END return 0;' if tr else f'return {ret};')
INL='static void setv(int32* p, int32 v) { *p = v; } static void sete(int32* p) { ext7(p); } static void sete2(int32* p) { *p = 3; ext5(p); } static void two(int32* p, int32* q, int32 v) { *p = v; *q = v + 1; } static void swp(int32* p, int32* q) { int32 a = *p; *p = *q; *q = a; } static int32 rd(int32* p) { return *p; } '
TY='struct sp { int32 a; int32 b; }; struct dd { int32* p; int32* q; }; struct gg { struct dd* in; int32 z; }; '
EX=TY+'extern struct dd* mk(int32* p, int32* q); extern struct gg* mk2(struct dd* e); extern int32* same(int32* p); extern void ext7(int32* p); extern void ext5(int32* p); extern void perm(int32* p, int32* q, int32 v); '+INL
KX='extern struct dd* mk(int32* p, int32* q) { produces *result; ensures aligned(result, 8); ensures result->p == p; ensures result->q == q; } extern struct gg* mk2(struct dd* e) { produces *result; ensures aligned(result, 8); ensures result->in == e; } extern int32* same(int32* p) { ensures result == p; } extern void ext7(int32* p) { owns p[0..1]; ensures p[0] == 7; } extern void ext5(int32* p) { owns p[0..1]; ensures p[0] == 5; } extern void perm(int32* p, int32* q, int32 v) { owns p[0..1]; ensures p[0] == v; }'
gs=[gen() for _ in range(N)]
h='#include <stdio.h>\n#include <stdlib.h>\ntypedef int int32; '+TY+'''
#define NI __attribute__((noinline))
NI static struct dd* mk(int32*p,int32*q){struct dd*r=malloc(sizeof *r);r->p=p;r->q=q;return r;} NI static struct gg* mk2(struct dd*e){struct gg*r=malloc(sizeof *r);r->in=e;r->z=0;return r;}
NI static int32* same(int32*p){return p;} NI static void ext7(int32*p){*p=7;} NI static void ext5(int32*p){*p=5;} NI static void perm(int32*p,int32*q,int32 v){*p=v;}
#define NM(z) ((z)==&x?0:(z)==&y?1:2)
#define PR(c) printf("%s %d %d %d %d %d %d %d %d %d\\n",c,i,x,y,s.a,NM(d->p),NM(d->q),NM(e->p),NM(q),NM(g->in->p));
#define HEAD PR("H")
#define END PR("E")
'''+INL
open(f'{D}/t.c','w').write(h+'\n'.join(f'NI static int32 f{k}(int32 n) {{ {src(g,1,0)} }}' for k,g in enumerate(gs))+'\nint main(void){'+''.join(f'printf("F {k} 0\\n");f{k}({g[5]});' for k,g in enumerate(gs))+'return 0;}')
outs=[]
for o in ('-O0','-O2'):
    subprocess.run(['gcc','-w',o,f'{D}/t.c','-o',f'{D}/t'],check=True); outs.append(subprocess.run([f'{D}/t'],capture_output=True,text=True).stdout)
assert outs[0]==outs[1]; os.remove(f'{D}/t')
T=[]
for l in outs[0].split('\n'):
    a=l.split()
    if not a: continue
    if a[0]=='F': T.append(([],[]))
    else: T[-1][a[0]=='E'].append(list(map(int,a[1:])))
runs=[]
for k,g in enumerate(gs):
    H,E=T[k]; E=E[0]; v,a,pre,body,n,kk=g; tab=[];pt=[]
    if body:
        for j,nm in enumerate(LV+PV):
            vs=[r[1+j] for r in H]; L=tab if j<3 else pt; val=lambda z:str(z) if j<3 else '&'+LV[z]
            if nm=='g->in->p': continue
            if len(set(vs))==1: L.append(f'invariant {nm} == {val(vs[0])};')
            else: L+=[f'invariant i == {r[0]} implies {nm} == {val(r[1+j])};' for r in H]
        pt.append('invariant g->in == e;')
    lits={int(z) for z in ' '.join(pre+body) if z.isdigit() and z>'1'}|{7,5,3}
    ch=[j for j in range(3) if E[1+j]!=v[j] or any(r[1+j]!=E[1+j] for r in H)]
    def emit(j,val,iv,nm,tru):
        prf=f'by {{ step_until(loop(0).entry); loop {{ {iv} invariant 0 <= i and i <= {n}; decreases {n} - i; }} step_until(function.exit); close(); }}' if body else ''
        q=f'{D}/{k}.{len(runs)}.{nm}.md'
        open(q,'w').write(f'# t\n```c filename=g.c\n{EX}\nint32 f(int32 n) {{ {src(g,0,LV[j])} }}\n```\n```click\nverifying "g.c";\n{KX}\nint32 f(int32 n) {{ requires n == {kk}; ensures result == {val}; }} {prf}\n```\n'); runs.append((q,tru))
    for j in ch:
        emit(j,E[1+j],' '.join(tab+pt),'tab',True)
        for val in sorted((lits|{v[j]}|{r[1+j] for r in H})-{E[1+j]}):
            if body:
                emit(j,val,' '.join(pt),'ptr',False)
                if val==H[0][1+j]: emit(j,val,f'invariant {LV[j]} == {val}; '+' '.join(pt),'inip',False)
            else: emit(j,val,'','str',False)
def go(r):
    try: q=subprocess.run([B,'verify',r[0]],capture_output=True,text=True,timeout=60)
    except subprocess.TimeoutExpired: return r,'TO',''
    return r,q.returncode,' '.join((q.stdout+q.stderr).split('\n')[1:5])[:230]
c=Counter()
with F.ThreadPoolExecutor(int(os.environ.get('J','2'))) as ex,open(f'{D}.res','w') as o:
    for (p,tru),rc,m in ex.map(go,runs):
        kind='loop' if 'loop(0)' in open(p).read() else 'line'; c[(rc,tru,kind)]+=1; print(rc,'T' if tru else 'F',p,m,sep='\t',file=o,flush=True)
        if rc==0 and not tru:
            B2=os.environ.get('B2'); print('BAD',p,'second build:',subprocess.run([B2,'verify',p],capture_output=True).returncode if B2 else '-',flush=True)
        elif not tru: os.remove(p)
print(N,sorted(c.items(),key=str),flush=True)
