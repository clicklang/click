import os
B='/tmp/claude-0/s/559362094638/scratchpad/p3/7645/'
def cfd(n,c,k):
    p=B+n; os.makedirs(p,exist_ok=True); open(p+'/p.c','w').write(c+'\n'); open(p+'/p.click','w').write('verifying "p.c";\n'+k+'\n'); open(p+'/e','w').write(n)
# 1 footprints
H='#include <string.h>\nextern int32* fresh(void);\nextern void drop(int32* p);\nvoid set(int32* p) { p[0] = 7; }\n'
KH='extern int32* fresh() { produces result[0..1]; }\nextern void drop(int32* p) { consumes p[0..1]; }\nvoid set(int32* p) { owns p[0..1]; ensures p[0] == 7; }\n'
def fp(n,loop,inv='0 <= i and i <= 2',dec='2 - i',extra='',v=1,ty='F',dcl=''):
    c=H+'int32 f(void) { int32* p; int32 r; int32 i; int32 j; %sp = fresh(); p[0] = 1; i = 0; j = 0; %s r = p[0]; drop(p); return r; }'%(dcl,loop)
    k=KH+'int32 f() { ensures result == %d; } by { step_until(loop(0).entry); loop { invariant %s; decreases %s; %s } have separate(loop(0).footprint, memory(p[0..1])) by close(); have p[0] == at(loop(0).entry, p[0]) by close(); have p[0] == 1 by close(); step_until(function.exit); close(); }'%(v,inv,dec,extra)
    cfd(ty+'_fp_'+n,c,k)
fp('base','while (i < 2) { if (i == 1) { p[0] = 7; } i = i + 1; }')
fp('first','while (i < 2) { if (i == 0) { p[0] = 7; } i = i + 1; }')
fp('call','while (i < 2) { if (i == 1) { set(p); } i = i + 1; }')
fp('memset','while (i < 2) { if (i == 1) { memset(p, 0, 4); } i = i + 1; }')
fp('for','for (i = 0; i < 2; i++) { if (i == 1) { p[0] = 7; } }')
fp('forinc','for (i = 0; i < 2; p[0] = 7, i++) { j = i; }')
fp('do','do { if (i == 1) { p[0] = 7; } i = i + 1; } while (i < 2);')
fp('dolast','do { p[0] = 7; i = i + 1; } while (i < 0);',inv='i == 0',dec='1')
fp('break','while (i < 2) { if (i == 1) { p[0] = 7; break; } i = i + 1; }')
fp('breakall','while (i < 2) { p[0] = 7; break; }')
fp('goto','while (i < 2) { if (i == 1) { p[0] = 7; goto out; } i = i + 1; } out: ;')
fp('cont','while (i < 2) { i = i + 1; if (i == 2) { p[0] = 7; continue; } }')
fp('guard','while ((p[0] = 7, i < 2)) { i = i + 1; }')
fp('guard0','while ((p[0] = 7, i < 0)) { i = i + 1; }')
fp('guardcall','while (({ set(p); i < 2; })) { i = i + 1; }')
fp('guardinc','while (i++ < 2) { if (i == 2) { p[0] = 7; } }',inv='0 <= i and i <= 2',dec='3 - i')
fp('inner','while (i < 2) { j = 0; while (j < 2) { if (i == 1) { if (j == 1) { p[0] = 7; } } j = j + 1; } i = i + 1; }',extra='maintain by { step(); loop { owns p[0..1]; invariant 0 <= j and j <= 2; decreases 2 - j; } step(); close(); }')
fp('innerbrk','while (i < 2) { j = 0; while (j < 2) { p[0] = 7; break; } i = i + 1; }',extra='maintain by { step(); loop { owns p[0..1]; invariant 0 <= j and j <= 2; decreases 2 - j; } step(); close(); }')
fp('single','while (i < 1) { p[0] = 7; i = i + 1; }',inv='0 <= i and i <= 1',dec='1 - i')
fp('one','while (i == 0) { p[0] = 7; i = 1; }',inv='0 <= i and i <= 1',dec='1 - i')
fp('alias','q = p; while (i < 2) { if (i == 1) { q[0] = 7; } i = i + 1; }',dcl='int32* q; ')
fp('and','while (i < 2 && p[0] == 1) { p[0] = 7; i = i + 1; }')
fp('sw','while (i < 2) { switch (i) { case 1: p[0] = 7; break; default: j = 1; } i = i + 1; }')
fp('ptrloc','while (i < 2) { int32* q = p; if (i == 1) { *q = 7; } i = i + 1; }')
fp('none','while (i < 2) { j = i; i = i + 1; }',ty='T'); fp('locarr','while (i < 2) { z[i] = 3; i = i + 1; }',ty='T',dcl='int32 z[2]; '); fp('brk','while (i < 2) { if (i == 1) { break; } i = i + 1; }',ty='T')
fp('other','while (i < 2) { if (i == 1) { q[0] = 7; } i = i + 1; } drop(q);',ty='T',dcl='int32* q; q = fresh(); ')
# 2 aliases of local arrays: outer keeps x[0]==1 without invariant
SM='#include <string.h>\nextern int32* same(int32* p);\nextern int32* next(int32* p);\nextern int32* pick(int32* p, int32* q);\nextern void set(int32* p);\nextern void set1(int32* p);\nstruct s { int32 a; int32 b; };\nstruct w { int32* p; };\nextern void setw(struct w* h);\n'
KS='extern int32* same(int32* p) { ensures result == p; }\nextern int32* next(int32* p) { ensures result == p + 1; }\nextern int32* pick(int32* p, int32* q) { ensures result == p or result == q; }\nextern void set(int32* p) { owns p[0..2]; }\nextern void set1(int32* p) { owns p[0..1]; }\nextern void setw(struct w* h) { views h->p; owns (h->p)[0..2]; }\n'
def al(n,pre,body,ret='x[0]',v=1,extra='',inv='0 <= i and i <= 2',ty='F',dcl='int32 x[2]; x[0] = 1; x[1] = 1; ',mt=''):
    c=SM+'int32 f(int32* m) { %sint32* a; int32 i; int32 j; int32 r; r = 0; j = 0; %s i = 0; while (i < 2) { %s i = i + 1; } return %s; }'%(dcl,pre,body,ret)
    k=KS+'int32 f(int32* m) { owns m[0..2]; ensures result == %d; } by { step_until(loop(0).entry); loop { invariant %s; %s decreases 2 - i; %s } }'%(v,inv,extra,mt)
    cfd(ty+'_al_'+n,c,k)
al('set','a = same(x);','set(a);'); al('store','a = same(x);','a[0] = 7;'); al('memset','a = same(x);','memset(a, 0, 8);'); al('memcpy','a = same(x);','memcpy(a, m, 8);')
al('next','a = next(x);','set1(a);',ret='x[1]'); al('nextst','a = next(x);','a[0] = 7;',ret='x[1]'); al('nextms','a = next(x);','memset(a, 0, 4);',ret='x[1]'); al('nextback','a = next(x);','set1(a - 1);',ret='x[0]')
al('nextin','a = same(x);','set1(a + 1);',ret='x[1]'); al('next2','a = next(same(x));','set1(a);',ret='x[1]')
al('scal','a = same(&x);','set1(a);',ret='x',dcl='int32 x; x = 1; '); al('scalst','a = same(&x);','*a = 7;',ret='x',dcl='int32 x; x = 1; '); al('scalms','a = same(&x);','memset(a, 0, 4);',ret='x',dcl='int32 x; x = 1; ')
al('stru','a = same(&x.b);','set1(a);',ret='x.b',dcl='struct s x; x.a = 1; x.b = 1; '); al('stru0','a = same(&x.a);','set1(a + 1);',ret='x.b',dcl='struct s x; x.a = 1; x.b = 1; '); al('strums','a = same(&x.a);','memset(a, 0, 8);',ret='x.b',dcl='struct s x; x.a = 1; x.b = 1; ')
al('wrap','h.p = same(x);','setw(&h);',dcl='int32 x[2]; struct w h; x[0] = 1; x[1] = 1; '); al('wrap2','h.p = x;','setw(&h);',dcl='int32 x[2]; struct w h; x[0] = 1; x[1] = 1; '); al('wrapm','h.p = same(x);','set(h.p);',dcl='int32 x[2]; struct w h; x[0] = 1; x[1] = 1; ')
al('chain','a = same(same(x));','set(a);'); al('inside','a = m;','a = same(x); set(a);'); al('insidet','a = m;','set(same(x));'); al('insidest','a = m;','same(x)[0] = 7;')
al('cond','a = pick(x, m);','if (a == x) { set(a); }',extra='invariant a == x or a == m;'); al('condlate','a = pick(x, m);','set(a); if (a == x) { r = 1; }',extra='invariant a == x or a == m;',mt='maintain by { if a == x { step(); } else { have a == m by close(); step(); } step(); close(); }')
al('condst','a = pick(x, m);','if (a == x) { a[0] = 7; }',extra='invariant a == x or a == m;'); al('pickst','a = pick(x, m);','a[0] = 7;',extra='invariant a == x or a == m;',mt='maintain by { if a == x { step(); } else { have a == m by close(); step(); } step(); close(); }')
IN='maintain by { step(); loop { owns %s; invariant 0 <= j and j <= 2; decreases 2 - j; } step(); close(); }'
al('inner','a = same(x);','j = 0; while (j < 2) { a[0] = 7; j = j + 1; }',mt=IN%'a[0..2]'); al('innercall','a = same(x);','j = 0; while (j < 2) { set(a); j = j + 1; }',mt=IN%'a[0..2]'); al('innerbrk','a = same(x);','j = 0; while (j < 2) { a[0] = 7; break; }',mt=IN%'a[0..2]'); al('innernext','a = next(x);','j = 0; while (j < 2) { a[0] = 7; j = j + 1; }',mt=IN%'a[0..1]',ret='x[1]'); al('innerlast','a = same(x);','j = 0; while (j < 2) { if (j == 1) { a[0] = 7; } j = j + 1; }',mt=IN%'a[0..2]')
al('two','a = same(x);','set(b);',dcl='int32 x[2]; int32* b; x[0] = 1; x[1] = 1; b = same(x); ')
al('Tm','a = same(m);','set(a);',ty='T'); al('Tinv','a = same(x);','a = a;',ty='T'); al('Tset','a = same(m);','a[0] = 7;',ty='T'); al('Tms','a = same(m);','memset(a, 0, 8);',ty='T')
