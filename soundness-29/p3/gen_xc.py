exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])

import re
def fr(b):
    fs=[]
    for m in re.finditer(r'\*(\w+) = (mk|two|ms|malloc|calloc)\(',b): fs.append(m.group(1))
    if not fs or 'free(' in b: return b
    m=re.match(r'(.*)return ([^;]*);(\s*)$',b,re.S)
    if not m: return b
    e=m.group(2)
    return m.group(1)+'int zz = %s; '%e+' '.join('free(%s);'%x for x in fs)+' return zz;'
O='7681z'
D='#include <stdlib.h>\nstruct s { int u; int v; int *n; };\nint *mk(void);\nint *any(void);\nvoid touch(int *a);\nvoid drop(int *a);\nstruct s *ms(void);\nvoid ds(struct s *a);\nint *two(void);\nvoid look(int *a);\n'
DK='extern int32* mk() { produces allocation(result, 4); ensures owns result[0..1]; }\n'
# use produces form
DK='extern int32* mk() { allocates(result, 4); produces result[0..1]; }\nextern int32* any() { produces result[0..1]; }\nextern void touch(int32* a) { owns a[0..1]; ensures *a == 2; }\nextern void drop(int32* a) { consumes a[0..1]; }\nextern struct s* ms() { allocates(result, 16); produces *result; }\nextern void ds(struct s* a) { consumes *a; }\nextern int32* two() { allocates(result, 8); produces result[0..2]; }\nextern void look(int32* a) { views a[0..1]; }\n'
def t(n,body,good,badv,sig='void',ck='',ksig=''):
    for l,v in (('T',good),('F',badv)): cfd(O,'%s_%s'%(l,n),D+'int t(%s) { %s }\n'%(sig,fr(body)),DK+'int32 t(%s) { %s ensures result == %s; }\n'%(ksig,ck,v))
bs={'mk':('int *b = mk();','drop(b);'),'two0':('int *b = two();',''),'two1':('int *w = two(); int *b = w + 1;',''),'loc':('int x = 0; int *b = &x;',''),'arr':('int x[2]; x[0] = 0; x[1] = 0; int *b = x + 1;',''),'fld':('struct s *w = ms(); int *b = &w->u;',''),'fldv':('struct s *w = ms(); int *b = &w->v;','')}
qs={'any':('int *q = any();','drop(q);'),'qtwo':('int *w2 = two(); int *q = w2 + 1;',''),'qloc':('int y = 0; int *q = &y;',''),'qfld':('struct s *w3 = ms(); int *q = &w3->u;',''),'qfldv':('struct s *w3 = ms(); int *q = &w3->v;','')}
for k,(bd,be) in bs.items():
    for j,(qd,qe) in qs.items():
        t('%s_%s'%(k,j),'%s %s *q = 5; touch(b); int r = *b; %s %s return r;'%(bd,qd,'' if 1 else be,''),2,5)
        t('%s_%s_dir'%(k,j),'%s %s *b = 2; *q = 5; int r = *b; return r;'%(bd,qd),2,5)
        t('%s_%s_rev'%(k,j),'%s %s *b = 2; *q = 5; look(b); *b = 3; int r = *q; return r;'%(bd,qd),5,3)
P='int *b, int *q, int i, int j'; KP='int32* b, int32* q, int32 i, int32 j'
CK='owns b[0..4]; owns q[0..4]; requires 0 <= i and i < 4; requires 0 <= j and j < 4;'
t('par','q[j] = 5; b[i] = 2; q[j] = 7; return b[i];',2,7,P,CK,KP); t('par2','b[i] = 2; q[i] = 5; return b[i];',2,5,P,CK,KP); t('parij','b[i] = 2; b[j] = 5; return b[i];','(if i == j { 5 } else { 2 })',2,P,CK,KP); t('parij5','b[i] = 2; b[j] = 5; return b[i];','(if i == j { 5 } else { 2 })',5,P,CK,KP); t('pari0','b[i] = 2; b[0] = 5; return b[i];','(if i == 0 { 5 } else { 2 })',2,P,CK,KP); t('pcall','b[i] = 2; q[j] = 5; look(q); return b[i] + q[j];',7,10,P,CK,KP); t('pinc','b[i] = 2; q[i] = 5; b[i] += q[i]; q[i] = 1; return b[i];',7,3,P,CK,KP); t('pold','int o = b[i]; q[i] = o + 1; return b[i] - o;',0,1,P,CK,KP)
# possibly equal pointers: one own, other view alias
A='int *b, int *q'; KA='int32* b, int32* q'
t('eqv','if (b == q) { *b = 5; return *q; } return 5;',5,2,A,'owns b[0..1]; ',KA)
t('vsame','int *z = q; if (*b == 1) { z = b; } *b = 2; *z = 5; return *b;','(if old(*b) == 1 { 5 } else { 2 })',2,A,'owns b[0..1]; owns q[0..1];',KA)
t('vsame2','int *z = q; if (*b == 1) { z = b; } *z = 5; *b = 2; return *z;','(if old(*b) == 1 { 2 } else { 5 })',5,A,'owns b[0..1]; owns q[0..1];',KA)
t('tern','int o = *b; int *z = o == 1 ? b : q; *b = 2; *z = 5; return *b;','(if old(*b) == 1 { 5 } else { 2 })',2,A,'owns b[0..1]; owns q[0..1];',KA)
# unwritten
for n,b in {'un':'int *b = malloc(4); if (!b) { return 0; } int *q = any(); *q = 5; int r = *b; free(b); drop(q); return r;','un2':'int *q = any(); int *b = malloc(4); if (!b) { return 0; } *q = 5; int r = *b; return r;','un3':'int *b = malloc(8); if (!b) { return 0; } int *q = any(); b[1] = 1; *q = 5; int r = b[0]; return r;','unt':'int *b = malloc(4); if (!b) { return 0; } int x = 0; int *q = &x; *q = 5; int r = *b; return r;','unloc':'int x[2]; int *q = any(); *q = 5; x[1] = 0; int r = x[0]; return r;','unq':'int *b = malloc(4); if (!b) { return 0; } int *q = malloc(4); if (!q) { return 0; } *q = 5; int r = *b; return r;'}.items(): cfd(O,'F_'+n,D+'int t(void) { %s }\n'%fr(b),DK+'int32 t() { ensures true; }\n'); cfd(O,'T_'+n,D+'int t(void) { %s }\n'%b.replace('int r =','*b = 1; int r =' if 'loc' not in n else 'x[0] = 1; int r =').replace('= *b; return','= *b; return'),DK+'int32 t() { ensures true; }\n')
def cz(n,b,g,bad): t(n,b,'0 or result == %s'%g,bad)
cz('cz','int *b = calloc(2, 4); if (!b) { return 0; } int *q = any(); *q = 5; int r = b[0]; return r;',0,5); cz('czw','int *b = calloc(2, 4); if (!b) { return 0; } int *q = b; q[1] = 5; int r = b[1]; return r;',5,'0'); 
t('czal','int *b = calloc(2, 4); if (!b) { return 5; } int *q = b + 1; touch(q); return b[1] + 3;',5,3); t('czi','int *b = calloc(4, 4); if (!b) { return 5; } b[i] = 5; return b[j] ;','5 or result == 0','0 and i != j','int i, int j','requires 0 <= i and i < 4; requires 0 <= j and j < 4;','int32 i, int32 j'); t('czi2','int *b = calloc(4, 4); if (!b) { return 0; } b[i] = 5; return b[j];','0 or i == j','0','int i, int j','requires 0 <= i and i < 4; requires 0 <= j and j < 4;','int32 i, int32 j')
# loops
t('loop','int *b = mk(); int *q = any(); *b = 2; for (int i = 0; i < 3; i++) { *q = i; } return *b;',2,0); t('swap','int *b = mk(); int *q = any(); *b = 2; *q = 5; int z = *b; *b = *q; *q = z; return *b;',5,2); t('swapq','int *b = mk(); int *q = any(); *b = 2; *q = 5; int z = *b; *b = *q; *q = z; return *q;',2,5); t('nxt','struct s *w = ms(); int y = 5; w->n = &y; w->u = 2; *w->n = 7; return w->u;',2,7); t('nxt2','struct s *w = ms(); int y = 5; w->n = &y; w->u = 2; *w->n = 7; return y;',7,5); t('byte','int *b = mk(); int *q = any(); *b = 2; *(char *)q = 5; return *b;',2,5); t('w8','int *b = two(); int *q = any(); b[0] = 2; b[1] = 0; *q = 5; return ((char *)b)[0];',2,5)
X='#include <stdlib.h>\nstruct o { int u; int v; };\nint **mk(struct o *o);\nint *m1(struct o *o);\nint ***m3(void);\n'; XK='extern int32** mk(struct o* o) { produces *result; ensures *result == &o->u; }\nextern int32* m1(struct o* o) { views *o; produces result[0..1]; }\n'
def x(n,b,g,bad):
    for l,v in (('T',g),('F',bad)): cfd('7681y','%s_%s'%(l,n),X.replace('int ***m3(void);\n','')+'int t(struct o *o) { %s }\n'%b,XK+'int32 t(struct o* o) { owns *o; ensures result == %s; }\n'%v)
x('d','int x = 5; int **d = mk(o); **d = 3; int r = *(&x); return r;',5,3); x('d2','int x = 5; int *p = &x; int **d = mk(o); **d = 3; return *p;',5,3); x('d3','int x = 5; int *p = &x; int **d = mk(o); **d = 3; return x;',5,3); x('m1','int x = 5; int *d = m1(o); *d = 3; return *(&x);',5,3); x('fld','int x = 5; int **d = mk(o); **d = 3; return o->u - o->u + *(&x);',5,3); x('arr','int x[2]; x[0] = 5; x[1] = 6; int **d = mk(o); **d = 3; return x[0];',5,3); x('arr1','int x[2]; x[0] = 6; x[1] = 5; int **d = mk(o); **d = 3; int *p = x + 1; return *p;',5,3); x('st','struct o x; x.u = 5; x.v = 6; struct o *p = &x; int **d = mk(o); **d = 3; return p->u;',5,3); x('st1','struct o x; x.u = 6; x.v = 5; struct o *p = &x; int **d = mk(o); **d = 3; return p->v;',5,3); x('ptr','int x = 5; int y = 6; int *p = &x; int **pp = &p; int **d = mk(o); *d = &y; return **pp;',5,6); x('ptr2','int x = 5; int y = 6; int *p = &x; int **pp = &p; int **d = mk(o); *d = &y; return **d;',6,5); x('pre','int **d = mk(o); int x = 5; **d = 3; return *(&x);',5,3); x('two','int x = 5; int **d = mk(o); int **e = mk(o); **d = 3; **e = 4; return *(&x);',5,3); x('two2','int x = 5; int **d = mk(o); int **e = mk(o); **d = 3; **e = 4; return **d;',3,4); x('two3','int **d = mk(o); int **e = mk(o); *d[0] = 3; *e[0] = 4; *d[0] = 5; return **e + **d;',9,10); x('cond','int x = 5; int **d = mk(o); if (o->u) { **d = 3; } return *(&x);',5,3); x('loop','int x = 5; int **d = mk(o); for (int i = 0; i < 2; i++) { **d = 3; } return *(&x);',5,3); x('o','int s = o->u; int **d = mk(o); **d = s + 1; return o->u - s;',0,1); x('ow','int s = o->v; int **d = mk(o); **d = s + 1; return o->v - s;',0,1)
for k,ty,ct in (('ll','long long','int64'),('sh','short','int16'),('ch','unsigned char','uint8'),('un','unsigned','uint32')): x('ty_'+k,'%s x = 5; int **d = mk(o); **d = 3; return (int)*(&x);'%ty,5,3)
