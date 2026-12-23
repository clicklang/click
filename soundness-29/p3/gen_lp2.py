import os
B='/tmp/claude-0/s/559362094638/scratchpad/p3/7645b/'
def cfd(n,c,k):
    p=B+n; os.makedirs(p,exist_ok=True); open(p+'/p.c','w').write(c+'\n'); open(p+'/p.click','w').write('verifying "p.c";\n'+k+'\n'); open(p+'/e','w').write(n)
# 1 footprints
H='#include <string.h>\nextern int32* fresh(void);\nextern void drop(int32* p);\nvoid set(int32* p) { p[0] = 7; }\n'
KH='extern int32* fresh() { produces result[0..1]; }\nextern void drop(int32* p) { consumes p[0..1]; }\nvoid set(int32* p) { owns p[0..1]; ensures p[0] == 7; }\n'
def fp(n,loop,inv='0 <= i and i <= 2',dec='2 - i',extra='',v=1,ty='F',dcl=''):
    c=H+'int32 f(void) { int32* p; int32 r; int32 i; int32 j; %sp = fresh(); p[0] = 1; i = 0; j = 0; %s r = p[0]; drop(p); return r; }'%(dcl,loop)
    k=KH+'int32 f() { ensures result == %d; } by { step_until(loop(0).entry); loop { invariant %s; decreases %s; %s } have separate(loop(0).footprint, memory(p[0..1])) by close(); have p[0] == at(loop(0).entry, p[0]) by close(); have p[0] == 1 by close(); step_until(function.exit); close(); }'%(v,inv,dec,extra)
    cfd(ty+'_fp_'+n,c,k)
# 2 aliases of local arrays: outer keeps x[0]==1 without invariant
SM='#include <string.h>\nextern int32* same(int32* p);\nextern int32* next(int32* p);\nextern int32* pick(int32* p, int32* q);\nextern void set(int32* p);\nextern void set1(int32* p);\nstruct s { int32 a; int32 b; };\nstruct w { int32* p; };\nextern void setw(struct w* h);\n'
KS='extern int32* same(int32* p) { ensures result == p; }\nextern int32* next(int32* p) { ensures result == p + 1; }\nextern int32* pick(int32* p, int32* q) { ensures result == p or result == q; }\nextern void set(int32* p) { owns p[0..2]; }\nextern void set1(int32* p) { owns p[0..1]; }\nextern void setw(struct w* h) { views h->p; owns (h->p)[0..2]; }\n'
def al(n,pre,body,ret='x[0]',v=1,extra='',inv='0 <= i and i <= 2',ty='F',dcl='int32 x[2]; x[0] = 1; x[1] = 1; ',mt=''):
    c=SM+'int32 f(int32* m) { %sint32* a; int32 i; int32 j; int32 r; r = 0; j = 0; %s i = 0; while (i < 2) { %s i = i + 1; } return %s; }'%(dcl,pre,body,ret)
    k=KS+'int32 f(int32* m) { owns m[0..2]; ensures result == %d; } by { step_until(loop(0).entry); loop { invariant %s; %s decreases 2 - i; %s } }'%(v,inv,extra,mt)
    cfd(ty+'_al_'+n,c,k)
IN='maintain by { step(); loop { owns %s; invariant 0 <= j and j <= 2; decreases 2 - j; } step(); close(); }'
Q=dict(ty='T',dcl='int32* q; q = fresh(); '); 
def fq(n,b,sep):
    fp(n,b+' drop(q);',**Q)
    f=B+'T_fp_'+n+'/p.click'; s=open(f).read()
    if sep: s=s.replace('have separate(loop(0).footprint','have separate(memory(q[0..1]), memory(p[0..1])) by close(); have separate(loop(0).footprint',1)
    open(f,'w').write(s)
for nm,cn in (('0','i == 0'),('1','i == 1'),('all','1')):
    for s in (0,1): fq('q%s%d'%(nm,s),'while (i < 2) { if (%s) { q[0] = 7; } i = i + 1; }'%cn,s)
M='maintain by { if a == x { step(); step(); } else { have a == m by close(); step(); } step(); close(); }'
al('condA','a = pick(x, m);','if (a == x) { set(a); }',extra='invariant a == x or a == m;',mt=M); al('condstA','a = pick(x, m);','if (a == x) { a[0] = 7; }',extra='invariant a == x or a == m;',mt=M)
al('conde','a = pick(x, m);','if (a == m) { r = 1; } else { a[0] = 7; }',extra='invariant a == x or a == m;',mt='maintain by { if a == m { step(); step(); } else { have a == x by close(); step(); step(); } step(); close(); }')
al('lateA','a = pick(x, m);','a[0] = 7; if (a == x) { r = 1; }',extra='invariant a == x or a == m;',mt='maintain by { if a == x { step(); step(); step(); } else { have a == m by close(); step(); step(); } step(); close(); }')
al('brk','a = same(x);','if (i == 1) { a[0] = 7; break; }'); al('last','a = same(x);','if (i == 1) { a[0] = 7; }'); al('lastcall','a = same(x);','if (i == 1) { set(a); }'); al('ret2','a = same(x);','if (i == 1) { set(a); return x[0]; }')
al('inv','a = same(x);','a[0] = 7;',extra='invariant x[0] == 1;'); al('glob','a = same(&G);','*a = 7;',ret='G',dcl=''); al('stat','a = same(&x);','*a = 7;',ret='x',dcl='static int32 x; x = 1; '); al('statset','a = same(&x);','set1(a);',ret='x',dcl='static int32 x; x = 1; '); al('big','a = same(x) + 1;','set1(a);',ret='x[1]')
al('uni','a = same(&x.a);','set1(a);',ret='x.b',dcl='union u x; x.b = 1; '); al('par','a = same(&z);','set1(a);',ret='z',dcl=''); al('chr','c = (char*)same(x);','c[0] = 7;',dcl='char* c; int32 x[2]; x[0] = 1; x[1] = 1; '); al('chrms','c = (char*)same(x);','memset(c, 0, 1);',dcl='char* c; int32 x[2]; x[0] = 1; x[1] = 1; ')
al('comp','a = same((int32[]){1, 1}); b = a;','set(a);',ret='b[0]',dcl='int32* b; '); al('x2d','a = same(x[1]);','set(a);',ret='x[1][0]',dcl='int32 x[2][2]; x[1][0] = 1; x[1][1] = 1; '); al('heap','b = fresh(); b[0] = 1; a = same(b);','a[0] = 7;',ret='b[0]',dcl='int32* b; ')
for n in ('glob','par','uni','heap'):
    f=B+'F_al_'+n
    if n=='glob':
        s=open(f+'/p.c').read(); open(f+'/p.c','w').write(s.replace('int32 f(int32* m) {','int32 G;\nint32 f(int32* m) { G = 1;')); s=open(f+'/p.click').read(); open(f+'/p.click','w').write(s.replace('owns m[0..2];','owns m[0..2]; owns G;'))
    if n=='par':
        s=open(f+'/p.c').read(); open(f+'/p.c','w').write(s.replace('int32 f(int32* m)','int32 f(int32* m, int32 z)')); s=open(f+'/p.click').read(); open(f+'/p.click','w').write(s.replace('int32 f(int32* m)','int32 f(int32* m, int32 z)').replace('owns m[0..2];','owns m[0..2]; requires z == 1;'))
    if n=='uni': s=open(f+'/p.c').read(); open(f+'/p.c','w').write(s.replace('struct s {','union u { int32 a; int32 b; };\nstruct s {'))
    if n=='heap':
        s=open(f+'/p.c').read(); open(f+'/p.c','w').write(s.replace('struct s {','extern int32* fresh(void);\nstruct s {').replace('return b[0]','return b[0]')); s=open(f+'/p.click').read(); open(f+'/p.click','w').write(s.replace('int32 f(int32* m)','extern int32* fresh() { produces result[0..1]; }\nint32 f(int32* m)').replace('decreases 2 - i;','owns b[0..1]; decreases 2 - i;'))
