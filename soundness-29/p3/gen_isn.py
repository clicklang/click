import os,subprocess
B='/tmp/claude-0/s/559362094638/scratchpad/p3/'
def put(d,n,c,k):
    p=B+d+'/'+n; os.makedirs(p,exist_ok=True); open(p+'/p.c','w').write(c+'\n'); open(p+'/p.click','w').write('verifying "p.c";\n'+k+'\n'); open(p+'/e','w').write(n)
os.makedirs(B+'7632',exist_ok=True)
CT={'double':'double','float':'float','long double':'long double','D':'double','const double':'double'}
def run(n,name,ty,decl='int %s(%s x) { return 7; }',pre='',arg='x',rty='int32',ft='double',post=''):
    d=decl%(name,ty); src=pre+d+'\n'+post+'int f(%s x) { return %s(%s); }'%(ft,name,arg)
    open(B+'7632/x.c','w').write(src+'\nextern int printf(const char*,...);\nint main(void){printf("%d",f(2.0));return 0;}\n')
    vals=[]
    for o in ('gcc -O0','gcc -O2','clang -O0','clang -O2'):
        r=subprocess.run(o.split()+['-w','-o',B+'7632/x',B+'7632/x.c','-lm'],capture_output=True,text=True)
        vals.append(subprocess.run([B+'7632/x'],capture_output=True,text=True).stdout if r.returncode==0 else 'X')
    ok=all(v=='7' for v in vals); print(n,vals)
    put('7632',('T_' if ok else 'F_')+n,src,'%s %s(%s x) { ensures result == 7; }\nint32 f(%s x) { ensures result == 7; }'%(rty,name,CT.get(ty,ty),ft))
for nm in ('isinf','isnan','isfinite','isnormal','signbit','finite','isnanf','isinff','isnanl','isinfl','fpclassify','__isnan','__finite','isgreater','isunordered','isinf_sign','issignaling'):
    run(nm+'_d',nm,'double')
for nm,t in (("isinff","float"),("isnanf","float"),("finitef","float"),("signbitf","float"),("abs","int"),("fabs","double"),("ffs","int"),("isdigit","int"),("isascii","int"),("toascii","int"),("popcount","int"),("isalpha","int"),("ilogb","double"),("isinfd32","float")): run(nm+"_own",nm,t,ft=t,rty="double" if nm=="fabs" else "int32",decl="double %s(%s x) { return 7; }" if nm=="fabs" else "int %s(%s x) { return 7; }")
for nm in ('isinf','isnan','isfinite','signbit','finite'):
    for t in ('float','long double'): run(nm+'_'+t.replace(' ','')[:5],nm,t,ft=t)
    run(nm+'_td',nm,'D',pre='typedef double D;\n'); run(nm+'_c',nm,'const double'); run(nm+'_st',nm,'double','static int %s(%s x) { return 7; }'); run(nm+'_stp',nm,'double','static int %s(double);\nint '+nm+'(%s x) { return 7; }'); run(nm+'_ex',nm,'double','extern int %s(%s x) { return 7; }'); run(nm+'_exp',nm,'double','extern int %s(double);\nint '+nm+'(%s x) { return 7; }'); run(nm+'_si',nm,'double','signed %s(%s x) { return 7; }'); run(nm+'_long',nm,'double','long %s(%s x) { return 7; }',rty='int64'); run(nm+'_uns',nm,'double','unsigned %s(%s x) { return 7; }',rty='uint32'); run(nm+'_inl',nm,'double','static inline int %s(%s x) { return 7; }'); run(nm+'_arg',nm,'double',ft='float',arg='x'); run(nm+'_par',nm,'double',arg='(x)'); run(nm+'_late',nm,'double') ; run(nm+'_fd',nm,'double',ft='double',arg='x + 0.0')
    run(nm+'_tdi',nm,'double','I %s(%s x) { return 7; }',pre='typedef int I;\n')
    run(nm+'_math',nm,'double',pre='#include <math.h>\n#undef %s\n'%nm)
# struct members #7637
S='struct U { int a; int b; };\nstruct S { struct U t; int z; };\nstruct V { struct S in; int w; };\nstruct R { struct U t[2]; };\n'
def m(n,args,kargs,body,cl,ens,ty='F'): put('7637',ty+'_'+n,S+'int h(%s) { %s return 0; }'%(args,body),'int32 h(%s) { %s ensures %s; }'%(kargs,cl,ens))
A=('struct S *s','struct S* s','s->t.a = 1;','requires s->t.a == 0; owns *s;')
for n,e in {'eq':'s->t == old(s->t)','rev':'old(s->t) == s->t','ne':'not (s->t != old(s->t))','imp':'s->z == s->z implies s->t == old(s->t)','and':'s->t == old(s->t) and s->z == s->z','star':'*s == old(*s)','ex':'exists(k: int32) { k == 0 and s->t == old(s->t) }','at':'at(function.entry, s->t) == s->t','arrow0':'s[0].t == old(s[0].t)','deref':'(*s).t == old((*s).t)','let':'(let u = old(s->t); u == s->t)','lete':'(let u = s; u->t == old(u->t))','list':'[s->t] == [old(s->t)]','tup':'(s->t, 1) == (old(s->t), 1)','addr':'(s->t as int64) == (old(s->t) as int64)','plus':'s[1 - 1].t == old(s[1 - 1].t)','if':'(if s->t == old(s->t) { 1 } else { 2 }) == 1','fun':'same(s->t, old(s->t))'}.items(): m(n,*A[:3],A[3],e)
for n,e in {'eq':'s->t == old(s->t)','star':'*s == old(*s)','arrow0':'s[0].t == old(s[0].t)','rev':'old(s->t) == s->t','at':'at(function.entry, s->t) == s->t'}.items(): m(n,A[0],A[1],'','owns *s;',e,'T')
m('z','struct S *s','struct S* s','s->z = 1;','owns *s;','s->t == old(s->t)','T'); m('amp','struct S *s','struct S* s','s->t.a = 1;','owns *s;','&s->t == old(&s->t)','T')
W=('struct V *v','struct V* v','v->in.t.a = 1;','requires v->in.t.a == 0; owns *v;')
for n,e in {'n1':'v->in == old(v->in)','n2':'v->in.t == old(v->in.t)','n3':'*v == old(*v)'}.items(): m(n,*W[:3],W[3],e)
for n,e in {'n1':'v->in == old(v->in)','n2':'v->in.t == old(v->in.t)'}.items(): m(n,W[0],W[1],'v->w = 1;','owns *v;',e,'T')
m('n4','struct V *v','struct V* v','v->in.z = 1;','owns *v;','v->in.t == old(v->in.t)','T')
Q=('struct S *s, struct S *q','struct S* s, struct S* q'); O2='owns *s; owns *q;'
m('cp',*Q,'s->t = q->t;',O2,'s->t == q->t','T'); m('cpf',*Q,'s->t = q->t; s->t.b = q->t.b;',O2,'s->t == q->t and s->t.a == q->t.a','T'); m('cpx',*Q,'s->t.a = q->t.a;',O2,'s->t == q->t'); m('same',*Q,'','views *s; views *q; requires s == q;','s->t == q->t','T'); m('diff',*Q,'','views *s; views *q;','s->t == q->t'); m('diffne',*Q,'','views *s; views *q; requires s != q;','s->t != q->t'); m('req',*Q,'','views *s; views *q; requires s->t == q->t;','s->t.b == q->t.b','T'); m('reqx',*Q,'','views *s; views *q; requires s->t == q->t;','s == q'); m('reqx2',*Q,'','views *s; views *q; requires s->t == q->t;','s->z == q->z')
RR=('struct R *r','struct R* r'); m('arr',*RR,'r->t[0].a = 1;','requires r->t[0].a == 0; owns *r;','r->t[0] == old(r->t[0])'); m('arr1',*RR,'r->t[0].a = 1;','owns *r;','r->t[1] == old(r->t[1])','T'); m('arrall',*RR,'r->t[0].a = 1;','requires r->t[0].a == 0; owns *r;','r->t == old(r->t)'); m('arrdec',*RR,'r->t[0].a = 1;','requires r->t[0].a == 0; owns *r;','*r->t == old(*r->t)')
# globals / separate (#7641)
def g(n,c,k): put('7641',n,c,k)
G='static int g; int h;\n'
g('F_sepself',G+'int set(int *o) { *o = 1; g = 2; return *o; }\nint run(void) { return set(&g); }','int32 set(int32* o) { owns *o; owns g; requires separate(memory(*o), memory(g)); ensures result == 1; }\nint32 run() { owns g; ensures result == 1; }'); g('F_seph',G+'int f(int *o) { *o = 1; return h; }\nint run(void) { h = 0; return f(&h); }','int32 f(int32* o) { owns *o; requires separate(memory(*o), memory(h)); ensures h == old(h); }\nint32 run() { owns h; ensures result == 0; }')
g('F_wide','static int g; int f(char *o) { *o = 1; return 1; }\nint run(void) { return f((char *)&g + 3); }','int32 f(int8* o) { owns *o; requires separate(memory(*o), memory(g)); ensures result == 1; }\nint32 run() { owns g; ensures result == 1; }'); g('F_arrg','int a[4]; int f(int *o) { *o = 1; return 1; }\nint run(void) { return f(&a[3]); }','int32 f(int32* o) { owns *o; requires separate(memory(*o), memory(a[0..4])); ensures result == 1; }\nint32 run() { owns a[0..4]; ensures result == 1; }')
g('T_sep',G+'int f(int *o) { *o = 1; g = 2; return *o; }','int32 f(int32* o) { owns *o; owns g; requires separate(memory(*o), memory(g)); ensures result == 1; }'); g('T_view',G+'int f(void) { return h; }','int32 f() { views h; requires viewable(memory(h)); ensures result == h; }'); g('T_arrg','int a[4]; int f(int *o) { *o = 1; return 1; }','int32 f(int32* o) { owns *o; requires separate(memory(*o), memory(a[0..4])); ensures result == 1; }'); g('T_run',G+'int f(int *o) { *o = 1; return 1; }\nint run(void) { return f(&h); }','int32 f(int32* o) { owns *o; requires separate(memory(*o), memory(g)); ensures result == 1; }\nint32 run() { owns h; ensures result == 1; }')
