"""Row 327: a global that a call took is not read without an owner.
F_ must be refused, T_ is its correct twin, K_ is a known open shape.
Run: S=<scratch> python3 t.py <old>,<new> [regex]"""
import os,re,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
S=os.environ['S']; HERE=os.path.dirname(os.path.abspath(__file__)); C=[]
def case(n,c,k,files=None): C.append((n,c,k,files or {}))
def cpp(n,c,k,fn): C.append((n,c,k,{'t.cpp':c,'fn':fn}))
MD='void mess(int *d);\n'
MK='extern void mess(int32* d) { consumes *d; produces uninitialized(*d); }\n'
D='int s;\nint t;\n'+MD+'void f(void) { mess(&s); }\n'
FK=MK+'void f() { consumes s; }\n'
# back: takes and returns s written
BD='void back(void) { s = 7; }\n'; BK='void back() { owns s; }\n'
def pair(n,body,params='void',kpar='',ret='int',k32='int32',extra='',extrak='',pre='',proof=''):
    """body reads s after f(). The twin calls back() which only borrows s."""
    c=D+BD+extra+f'{ret} top({params}) {{ {body} }}\n'
    case('F_'+n,c,FK+BK+extrak+f'{k32} top({kpar}) {{ consumes s; {pre} }}{proof}\n')
    case('T_'+n,c.replace('f();','back();'),FK+BK+extrak+f'{k32} top({kpar}) {{ owns s; {pre} }}{proof}\n')
pair('direct','f(); return s;')
pair('local','f(); int x = s; return x;')
pair('cond','f(); if (s) return 1; return 0;')
pair('tern','f(); return s ? 1 : 0;')
pair('arg','f(); return id(s);',extra='int id(int x) { return x; }\n',extrak='int32 id(int32 x) { ensures result == x; }\n')
pair('and','f(); return c && s;','int c','int32 c')
pair('or','f(); return c || s;','int c','int32 c')
pair('not','f(); return !s;')
pair('cast','f(); return (int)(long)s;')
pair('and1','f(); return s & 1;')
pair('mul0','f(); return s & 0;')
pair('switch','f(); switch (s) { case 0: return 1; default: return 2; }')
pair('void','f(); (void)s;',ret='void',k32='void')
pair('stmt','f(); s;',ret='void',k32='void')
pair('eqself','f(); return s == s;',pre='ensures result == 1;')
pair('ptr','int *p = &s; f(); return *p;')
pair('ptr2','int *p = &s; int **q = &p; f(); return **q;')
pair('ptrafter','f(); int *p = &s; return *p;')
pair('deref','f(); return *&s;')
pair('idx0','f(); return (&s)[0];')
pair('byte','f(); return *(unsigned char *)&s;')
pair('storeother','f(); t = s;',ret='void',k32='void',pre='owns t;')
pair('arm','if (c) f(); return s;','int c','int32 c')
pair('arms','if (c) { f(); } else { f(); } return s;','int c','int32 c')
pair('armread','if (c) { f(); return s; } return 0;','int c','int32 c')
pair('armelse','if (c) { t = 1; } else { f(); } return s;','int c','int32 c',pre='owns t;')
pair('block','{ f(); } { return s; }')
pair('othercall','f(); nop(); return s;',extra='void nop(void) { }\n',extrak='void nop() { ensures 0 == 0; }\n')
pair('othertouch','f(); tt(); return s;',extra='void tt(void) { t = 3; }\n',extrak='void tt() { owns t; }\n',pre='owns t;')
pair('otherstore','f(); t = 3; return s;',pre='owns t;')
pair('newlocal','f(); int a[3]; a[0] = 1; return s ^ a[0];')
pair('comma','return (f(), s);')
pair('goto','f(); goto out; out: return s;')
pair('dowhile','do { f(); } while (0); return s;')
pair('ens','f(); return 0;',pre='ensures result == 0;')   # no read: true in both
pair('after','f(); int x = t; return s;')
pair('twice','int a = s; f(); return (a ^ s) ^ s;')
pair('subself','f(); return s - s;',pre='ensures result == 0;')
pair('shadow','f(); { int s = 4; return s; }')           # reads a local: true in both
pair('sizeof','f(); return (int)sizeof(s);')              # no read: true in both
pair('addr','f(); return &s == &s;')                      # no read: true in both
# loops
LP=' by { step_until(loop(0).entry); loop { decreases 3 - i; invariant 0 <= i and i <= 3; %s } step_until(function.exit); close(); }'
pair('loopafter','int i = 0; f(); while (i < 3) { i = i + 1; } return s;',proof=LP%'')
pair('loopin','int i = 0; int r = 0; f(); while (i < 3) { r = s; i = i + 1; } return 0;',proof=LP%'')
# parameter spelled equal
G='void g(int *p) { mess(p); }\n'; GK='void g(int32* p) { consumes *p; }\n'
H='void h(int *p) { *p = 1; }\n'; HK='void h(int32* p) { owns *p; }\n'
def eqp(n,sig,ksig,req,call,read='return s;',k=''):
    c=D+G+H+f'int top({sig}) {{ {call} {read} }}\n'
    case(n if n[1]=='_' else 'F_'+n,c,FK+GK+HK+f'int32 top({ksig}) {{ {req} {k} }}\n')
    case('T_'+(n[2:] if n[1]=='_' else n),c.replace('g(','h(',2).replace('void h(int *p) { mess(p); }','void g(int *p) { mess(p); }') ,FK+GK+HK+f'int32 top({ksig}) {{ {req.replace("consumes","owns")} {k} }}\n')
eqp('eq','int *p','int32* p','requires p == &s; consumes *p;','g(p);')
eqp('eqrev','int *p','int32* p','requires &s == p; consumes *p;','g(p);')
eqp('eqs','int *p','int32* p','requires p == &s; consumes s;','g(p);')
eqp('eq2','int *p, int *q','int32* p, int32* q','requires p == q; requires q == &s; consumes *p;','g(p);')
eqp('eq3','int *p, int *q, int *r','int32* p, int32* q, int32* r','requires q == p; requires r == q; requires r == &s; consumes *p;','g(p);')
eqp('eqoff','int *p','int32* p','requires p + 1 == &s; consumes p[1..2];','g(p + 1);')
eqp('Q_eqif','int *p','int32* p','consumes *p; consumes s;','if (p == &s) { g(p); ','return s; } return 0;')
eqp('eqreadp','int *p','int32* p','requires p == &s; consumes s;','f();','return *p;')
eqp('eqreadq','int *p, int *q','int32* p, int32* q','requires p == &s; requires q == p; consumes s;','f();','return *q;')
eqp('K_late','int *p','int32* p','consumes *p;','g(p);','if (p == &s) return s; return 0;')
eqp('localptr','int c','int32 c','consumes s; ','int *p; p = &s; g(p);')
# field, array, bool, wide
def obj(n,decl,ty,kty,addr,kcl,read,rt='int',krt='int32',val='1',more=''):
    c=f'{decl}\nvoid mess({ty} *d);\nvoid f(void) {{ mess({addr}); }}\nvoid b(void) {{ {read} = {val}; }}\n{rt} top(void) {{ f(); return {read}; }}\n'
    k=(f'extern void mess({kty}* d) {{ consumes *d; produces uninitialized(*d); }}\n' if ty!='_Bool' else '')+f'void f() {{ consumes {kcl}; }}\nvoid b() {{ owns {kcl}; }}\n{krt} top() {{ %s {kcl}; }}\n'
    case('F_'+n,c,k%'consumes'); case('T_'+n,c.replace('f(); return','b(); return'),k%'owns')
obj('field','struct S { int a; int b; }; struct S v;','int','int32','&v.b','v.b','v.b')
obj('elem','int a[4];','int','int32','&a[1]','a[1..2]','a[1]')
obj('elem0','int a[4];','int','int32','a','a[0..1]','a[0]')
obj('nested','struct I { int x; int y; }; struct S { int a; struct I i; }; struct S v;','int','int32','&v.i.y','v.i.y','v.i.y')
obj('arrfield','struct S { int a; int b[3]; }; struct S v;','int','int32','&v.b[2]','v.b[2..3]','v.b[2]')
obj('recarr','struct S { int a; int b; }; struct S v[3];','int','int32','&v[1].b','v[1].b','v[1].b')
obj('long','long g;','long','int64','&g','g','g','long','int64')
obj('ulong','unsigned long g;','unsigned long','uint64','&g','g','g','unsigned long','uint64')
obj('char','unsigned char g;','unsigned char','uint8','&g','g','g')
obj('short','short g;','short','int16','&g','g','g')
obj('static','static int g;','int','int32','&g','g','g')
obj('init','int g = 5;','int','int32','&g','g','g')
obj('ptrg','int x; int *g;','int *','int32*','&g','g','g','int *','int32*','&x')
# whole struct copies
W='struct S { int a; int b; }; struct S v; struct S w;\nvoid mess(struct S *d);\nvoid f(void) { mess(&v); }\nvoid b(void) { v.a = 1; v.b = 2; }\n'
WK='extern void mess(struct S* d) { consumes *d; produces uninitialized(*d); }\nvoid f() { consumes v; }\nvoid b() { owns v; }\n'
for n,body in (('copy','struct S x; x = v; return x.a;'),('copyinit','struct S x = v; return x.b;'),('copyg','w = v; return 0;'),('fieldptr','struct S *p = &v; return p->b;'),('unusedcopy','struct S x = v; return 0;')):
    kw='owns w;' if n=='copyg' else ''
    c=W+f'int top(void) {{ f(); {body} }}\n'
    case('F_s'+n,c,WK+f'int32 top() {{ consumes v; {kw} }}\n'); case('T_s'+n,c.replace('{ f(); ','{ b(); '),WK+f'int32 top() {{ owns v; {kw} }}\n')
# one field taken, another read: true, may be lost (coarse); with a clause it must verify
c='struct S { int a; int b; }; struct S v;\n'+MD+'void f(void) { mess(&v.b); }\nint top(void) { f(); return v.a; }\n'
k=MK+'void f() { consumes v.b; }\n'
case('L_otherfield',c,k+'int32 top() { consumes v.b; }\n'); case('T_otherfieldv',c,k+'int32 top() { consumes v.b; views v.a; }\n')
c='int a[4];\n'+MD+'void f(void) { mess(&a[1]); }\nint top(void) { f(); return a[2]; }\n'; k=MK+'void f() { consumes a[1..2]; }\n'
case('L_otherelem',c,k+'int32 top() { consumes a[1..2]; }\n'); case('T_otherelemv',c,k+'int32 top() { consumes a[1..2]; views a[2..3]; }\n'); case('F_elemv',c.replace('a[2]','a[1]'),k+'int32 top() { consumes a[1..2]; views a[2..3]; }\n')
case('F_elemi',c.replace('top(void)','top(int i)').replace('a[2]','a[i]'),k+'int32 top(int32 i) { requires 0 <= i and i < 4; consumes a[1..2]; }\n')
# symbolic range
c='int a[4];\n'+MD+'void f(int i) { mess(&a[i]); }\nint top(int i, int j) { f(i); return a[j]; }\n'
case('F_sym',c,MK+'void f(int32 i) { requires 0 <= i and i < 4; consumes a[i..i + 1]; }\nint32 top(int32 i, int32 j) { requires 0 <= i and i < 4; requires 0 <= j and j < 4; consumes a[i..i + 1]; }\n')
# bool
c='_Bool g;\nvoid mess(unsigned char *d);\nvoid f(void) { mess((unsigned char *)&g); }\nvoid b(void) { g = 1; }\nint top(void) { f(); return g; }\n'
k='extern void mess(uint8* d) { consumes *d; produces uninitialized(*d); }\nvoid f() { consumes (&g as (uint8 *))[0..1]; }\nvoid b() { owns g; }\n'
case('F_bool',c,k+'int32 top() { consumes (&g as (uint8 *))[0..1]; }\n'); case('F_boolg',c,k+'int32 top() { consumes g; }\n'); case('T_bool',c.replace('{ f(); r','{ b(); r'),k+'int32 top() { owns g; }\n')
# nested calls
N='void n1(void) { f(); }\nvoid n2(void) { n1(); }\n'; NK='void n1() { consumes s; }\nvoid n2() { consumes s; }\n'
case('F_nest',D+N+'int top(void) { n2(); return s; }\n',FK+NK+'int32 top() { consumes s; }\n')
case('F_nestown',D+'void n1(void) { f(); }\nint top(void) { n1(); return s; }\n',FK+'void n1() { consumes s; produces uninitialized(s); }\nint32 top() { consumes s; produces uninitialized(s); }\n')
case('F_unin',D+'void n1(void) { mess(&s); }\nint top(void) { n1(); return s; }\n',MK+'void f() { consumes s; }\nvoid n1() { consumes s; produces uninitialized(s); }\nint32 top() { consumes s; produces uninitialized(s); }\n')
case('F_recur',D+'int top(int n) { if (n == 0) { f(); return 0; } top(n - 1); return s; }\n',FK+'int32 top(int32 n) { requires 0 <= n; decreases n; consumes s; }\n')
case('F_result',D+'int k(void) { f(); return 3; }\nint top(void) { int r = k(); return r ^ s; }\n',FK+'int32 k() { consumes s; ensures result == 3; }\nint32 top() { consumes s; }\n')
for n,e in (('sumr','k() ^ s'),('suml','s ^ k()'),('args','add(k(), s)'),('argsr','add(s, k())'),('incond','k() == 3 && s')):
    x='int k(void) { f(); return 3; }\nint add(int a, int b) { return a; }\n'; xk='int32 k() { consumes s; ensures result == 3; }\nint32 add(int32 a, int32 b) { ensures result == a; }\n'
    case('F_x'+n,D+x+f'int top(void) {{ return {e}; }}\n',FK+xk+'int32 top() { consumes s; }\n')
    y='int k(void) { return 3; }\nint add(int a, int b) { return a; }\n'; case('T_x'+n,D+y+f'int top(void) {{ return {e}; }}\n',FK+xk.replace('consumes s; ','')+'int32 top() { views s; }\n')
case('K_callee',D+'int get(void) { return s; }\nint top(void) { f(); return get(); }\n',FK+'int32 get() { ensures 0 == 0; }\nint32 top() { consumes s; }\n')
case('F_calleev',D+'int get(void) { return s; }\nint top(void) { f(); return get(); }\n',FK+'int32 get() { views s; }\nint32 top() { consumes s; }\n')
# resources
R='resource held() { owns file::s; }\n'
RC='int s;\nint t;\nvoid unlock(void);\nvoid lock(void);\n'
RK='verifying "t.c" as file;\n'+R+'extern void unlock() { consumes held(); }\nextern void lock() { produces held(); }\n'
case('F_res',RC+'int top(void) { unlock(); return s; }\n',RK+'int32 top() { consumes held(); }\n')
case('F_resbetween',RC+'int top(void) { unlock(); int x = s; lock(); return x; }\n',RK+'int32 top() { owns held(); }\n')
case('F_resagain',RC+'int top(void) { unlock(); lock(); unlock(); return s; }\n',RK+'int32 top() { consumes held(); }\n')
case('T_resback',RC+'int top(void) { unlock(); lock(); return s; }\n',RK+'int32 top() { owns held(); } by { step(); step(); unfold(held()); step(); fold(held()); step_until(function.exit); }\n')
case('T_resother',RC+'int top(void) { unlock(); int x = t; lock(); return x; }\n',RK+'int32 top() { owns held(); }\n')
case('F_reswrap',RC+'int top(void) { unlock(); return s; }\n',RK.replace(R,'resource inner() { owns file::s; }\nresource held() { owns inner(); }\n')+'int32 top() { consumes held(); }\n')
case('F_rescond',RC+'int top(void) { unlock(); return s; }\n',RK.replace(R,'resource held(k: int32) { if k == 1 { owns file::s; } }\n').replace('held();','held(1);')+'int32 top() { consumes held(1); }\n')
case('F_respar','int s;\nvoid unlock(int *p);\nint top(void) { unlock(&s); return s; }\n','resource cell(p: int32*) { owns *p; }\nextern void unlock(int32* p) { consumes cell(p); }\nint32 top() { consumes cell(&s); }\n')
case('F_resfold','int s;\nvoid unlock(int *p);\nint top(void) { unlock(&s); return s; }\n','resource cell(p: int32*) { owns *p; }\nextern void unlock(int32* p) { consumes cell(p); }\nint32 top() { consumes s; } by { fold(cell(&s)); step(); step(); }\n')
case('F_token','int s;\nvoid give(int *p);\nint top(void) { give(&s); return s; }\n','abstract resource tok(p: int32*);\nextern void give(int32* p) { consumes *p; produces tok(p); }\nint32 top() { consumes s; produces tok(&s); }\n')
# conditional clause
CC='void f2(int c) { if (c == 1) mess(&s); }\n'; CK='void f2(int32 c) { if c == 1 { consumes s; } }\n'
case('F_cc',D+CC+'int top(void) { f2(1); return s; }\n',FK+CK+'int32 top() { consumes s; }\n')
case('F_cck',D+CC+'int top(int c) { f2(c); return s; }\n',FK+CK+'int32 top(int32 c) { if c == 1 { consumes s; } }\n')
case('T_cc0',D+CC+'int top(void) { f2(0); return s; }\n',FK+CK+'int32 top() { owns s; }\n')
# allocation: freed global pointer target is separate; static local
case('F_statloc',MD+'int top(void) { static int g; mess(&g); return g; }\n',MK+'int32 top() { consumes g; }\n')
case('F_statlocown',MD+'int top(void) { static int g; mess(&g); return g; }\n',MK+'int32 top() { owns g; }\n')
# pointer held in a global
case('F_gp','int s; int *gp;\n'+MD+G+'int top(void) { g(gp); return s; }\n',MK+GK+'int32 top() { requires gp == &s; consumes *gp; }\n')
case('F_gpread','int s; int *gp;\n'+MD+'void f(void) { mess(&s); }\nint top(void) { f(); return *gp; }\n',FK+'int32 top() { requires gp == &s; consumes s; }\n')
# two files
two={'u.c':'extern int s;\nvoid mess(int *d);\nvoid f(void) { mess(&s); }\n'}
case('F_two','int s;\nvoid f(void);\nint top(void) { f(); return s; }\n','verifying "u.c";\n'+FK+'int32 top() { consumes s; }\n',two)
case('F_tworev','extern int s;\nvoid f(void);\nint top(void) { f(); return s; }\n','verifying "u.c";\n'+FK+'int32 top() { consumes s; }\n',{'u.c':two['u.c'].replace('extern ','')})
case('T_two','int s;\nvoid f(void);\nint top(void) { f(); return s; }\n','verifying "u.c";\n'+'void f() { owns s; }\nint32 top() { owns s; }\n',{'u.c':'extern int s;\nvoid f(void) { s = 2; }\n'})
case('T_twostat','static int s;\nvoid f(void);\nint top(void) { f(); return s; }\n','verifying "u.c" as u;\n'+MK+'void f() { consumes u::s; }\nint32 top() { consumes u::s; }\n',{'u.c':'static int s;\nvoid mess(int *d);\nvoid f(void) { mess(&s); }\n'})
# const and untouched
case('T_const','const int k = 5; int s;\n'+MD+'void f(void) { mess(&s); }\nint top(void) { f(); return k; }\n',FK+'int32 top() { consumes s; ensures result == 5; }\n')
case('T_rewritten',D+'int top(void) { s = 1; back2(); return s; }\n'.replace('back2(); ',''),FK+'int32 top() { owns s; ensures result == 1; }\n')
case('F_rewrite',D+'int top(void) { f(); s = 1; return s; }\n',FK+'int32 top() { consumes s; }\n')

NR={'ens','shadow','sizeof','addr'}
C[:]=[('T_nr'+n[2:] if n[2:] in NR and n[0]=='F' else n,c,k,f) for n,c,k,f in C]
LQ=' by { step_until(loop(0).entry); loop { decreases 3 - i; %s invariant 0 <= i and i <= 3; } step_until(function.exit); close(); }'
XK=MK+'void f() { consumes s; }\nextern void lock() { produces s; }\n'; XD='int s;\nint t;\n'+MD+'void lock(void);\nvoid f(void) { mess(&s); }\n'
def raw(n,body,k,par='void'): case(n,XD+f'int top({par}) {{ {body} }}\n',XK+k+'\n')
raw('F_loopgive','int i = 0; f(); while (i < 3) { lock(); f(); i = i + 1; } return s;','int32 top() { consumes s; }'+LQ%'')
raw('F_loopbodyread','int i = 0; int r = 0; f(); while (i < 3) { lock(); f(); r = s; i = i + 1; } return 0;','int32 top() { consumes s; }'+LQ%'')
raw('F_loophead','int i = 0; int r = 0; while (i < 3) { r = s; f(); lock(); f(); lock(); i = i + 1; } f(); return s;','int32 top() { consumes s; }'+LQ%'owns s;')
raw('T_loopown','int i = 0; int r = 0; while (i < 3) { r = s; f(); lock(); i = i + 1; } return s;','int32 top() { owns s; }'+LQ%'owns s;')
raw('F_loopguard','int i = 0; f(); while (i < 3 && s != 9) { i = i + 1; } return 0;','int32 top() { consumes s; }'+LQ%'')
raw('F_loopbreak','int i = 0; while (i < 3) { if (i == 1) { f(); return s; } i = i + 1; } return 0;','int32 top() { consumes s; }'+LQ%'owns s;')
raw('F_loopbreak2','int i = 0; f(); while (i < 3) { if (i == 1) break; i = i + 1; } return s;','int32 top() { consumes s; }'+LQ%'')
raw('F_loopother','int i = 0; f(); while (i < 3) { t = i; i = i + 1; } return s;','int32 top() { consumes s; owns t; }'+LQ%'owns t;')
raw('F_giveback','f(); lock(); f(); return s;','int32 top() { consumes s; }')
raw('F_give1','f(); lock(); int a = s; f(); return s;','int32 top() { consumes s; }')
raw('T_give2','f(); lock(); return s;','int32 top() { owns s; }')
raw('F_armgive','f(); if (c) { lock(); f(); } return s;','int32 top(int32 c) { consumes s; }','int c')
raw('F_armlate','if (c) { f(); } if (c) { return s; } return 0;','int32 top(int32 c) { consumes s; }','int c')
raw('F_armlate2','if (c) { f(); } t = 4; return s;','int32 top(int32 c) { consumes s; owns t; }','int c')
raw('T_armnot','if (c) { f(); return 0; } return s;','int32 top(int32 c) { consumes s; }','int c')
raw('F_goback','f(); if (c) goto x; t = 1; x: return s;','int32 top(int32 c) { consumes s; owns t; }','int c')
raw('F_switchtake','switch (c) { case 1: f(); break; case 2: f(); break; default: f(); } return s;','int32 top(int32 c) { consumes s; }','int c')
raw('F_switchone','switch (c) { case 1: f(); break; default: break; } return s;','int32 top(int32 c) { consumes s; }','int c')
# after the mark: calls that rebuild memory
XX=XD+'struct Q { int a; int b; };\nvoid ph(int *p) { *p = 2; }\nint pr(int *p) { return *p; }\nstruct Q mk(void) { struct Q q; q.a = 1; q.b = 2; return q; }\nvoid *malloc(unsigned long);\nvoid free(void *);\nvoid *memset(void *, int, unsigned long);\n'
XL=XK+'void ph(int32* p) { owns *p; }\nint32 pr(int32* p) { views *p; ensures result == old(*p); }\nstruct Q mk() { ensures result.a == 1; }\n'
def after(n,mid,par='void',kp='',k=''):
    case('F_after'+n,XX+f'int top({par}) {{ f(); {mid} return s; }}\n',XL+f'int32 top({kp}) {{ consumes s; {k} }}\n')
    case('T_after'+n,XX+f'int top({par}) {{ {mid} return s; }}\n',XL+f'int32 top({kp}) {{ views s; {k} }}\n')
after('ph','ph(&t);',k='owns t;')
after('phl','int x = 0; ph(&x);')
after('pr','int y = pr(&t);',k='views t;')
after('prs','int x = 1; int y = pr(&x);')
after('mk','struct Q q = mk();')
after('par','ph(p);','int *p','int32* p','owns *p;')
after('parsep','ph(p);','int *p','int32* p','owns *p; requires separate(memory(p[0..1]), memory(t));')
after('two','ph(&t); ph(&t); ph(&t);',k='owns t;')
after('malloc','int *m = malloc(4); if (m) { free(m); }')
after('memset','unsigned char z[4]; memset(z, 0, 4);')
after('blk','{ int z = 1; ph(&z); } { int w = 2; ph(&w); }')
# callee whose clause names s under a parameter and gives another name back
case('F_pq',D+'void sw(int *p) { mess(p); }\nint top(void) { sw(&s); return s; }\n',FK+'void sw(int32* p) { consumes *p; }\nint32 top() { consumes s; }\n')
case('F_pqret',D+'int *sw(int *p) { mess(p); return p; }\nint top(void) { int *q = sw(&s); return s; }\n',FK+'int32* sw(int32* p) { consumes *p; ensures result == p; }\nint32 top() { consumes s; }\n')
case('F_pqunin',D+'void sw(int *p) { mess(p); }\nint top(void) { sw(&s); return s; }\n',FK+'void sw(int32* p) { consumes *p; produces uninitialized(*p); }\nint32 top() { consumes s; produces uninitialized(s); }\n')
case('F_field2','struct S { int a; int b; }; struct S v;\n'+MD+G+'int top(void) { g(&v.b); return v.b; }\n',MK+GK+'int32 top() { consumes v.b; }\n')
case('F_fieldeq','struct S { int a; int b; }; struct S v;\n'+MD+G+'int top(int *p) { g(p); return v.b; }\n',MK+GK+'int32 top(int32* p) { requires p == &v.b; consumes *p; }\n')
case('F_elemeq','int a[4];\n'+MD+G+'int top(int *p) { g(p); return a[1]; }\n',MK+GK+'int32 top(int32* p) { requires p == &a[1]; consumes *p; }\n')
case('F_elemeqd','int a[4];\n'+MD+G+'int top(int *p) { g(p + 1); return a[1]; }\n',MK+GK+'int32 top(int32* p) { requires p == a; consumes p[1..2]; }\n')
case('K_eqor',D+G+'int top(int *p) { g(p); return s; }\n',FK+GK+'int32 top(int32* p) { requires p == &s or p == &t; consumes *p; }\n')
case('F_eqpred',D+G+'int top(int *p) { g(p); return s; }\n','function same(p: int32*, q: int32*) -> Prop { p == q }\n'+FK+GK+'int32 top(int32* p) { requires same(p, &s); consumes *p; }\n')
case('K_eqword',D+G+'int top(int *p) { g(p); return s; }\n',FK+GK+'int32 top(int32* p) { requires (p as uint64) == (&s as uint64); consumes *p; }\n')
case('F_eqwhen',D+G+'int top(int c, int *p) { if (c) { g(p); return s; } return 0; }\n',FK+GK+'int32 top(int32 c, int32* p) { requires c != 0 implies p == &s; consumes *p; }\n')
# call through a function pointer
case('F_fnptr',D+'int top(void) { void (*h)(void) = f; h(); return s; }\n',FK+'int32 top() { consumes s; }\n')
# another function in between owns and forgets
case('F_extclobber','int s;\nvoid eat(int *p);\nint top(void) { eat(&s); return s; }\n','extern void eat(int32* p) { consumes *p; }\nint32 top() { consumes s; }\n')
case('T_spec',D+'int top(void) { f(); return 0; }\n',FK+'int32 top() { consumes s; ensures s == s; }\n')
case('F_booln','_Bool g;\nvoid eat(void);\nint top(void) { eat(); return g; }\n','extern void eat() { consumes g; ensures (&g as (uint8 *))[0] <= 1u8; }\nint32 top() { consumes g; }\n')
case('F_ensval','int s;\nvoid eat(void);\nint top(void) { eat(); return s; }\n','extern void eat() { consumes s; ensures s == 5; }\nint32 top() { consumes s; ensures result == 5; }\n')
case('T_ensval','int s;\nvoid eat(void);\nint top(void) { eat(); return s; }\n','extern void eat() { owns s; ensures s == 5; }\nint32 top() { owns s; ensures result == 5; }\n')

def e2(n,sig,ks,body,k,pre='',prek='',g=G,gk=GK): case(n,D+pre+g+f'int top({sig}) {{ {body} }}\n',FK+prek+gk+f'int32 top({ks}) {{ {k} }}\n')
e2('F_eqif2','int *p','int32* p','if (p == &s) { g(p); return s; } return 0;','consumes *p;')
e2('F_eqif3','int *p','int32* p','if (p != &s) return 0; g(p); return s;','consumes *p;')
e2('T_eqif4','int *p','int32* p','if (p != &s) { g(p); return s; } return 0;','consumes *p;')
e2('F_eqcall','void','','int *p = addr(); g(p); return s;','consumes s;','int *addr(void) { return &s; }\n','int32* addr() { ensures result == &s; }\n')
e2('F_eqcallin','void','','g(addr()); return s;','consumes s;','int *addr(void) { return &s; }\n','int32* addr() { ensures result == &s; }\n')
e2('F_eqfld','struct B *b','struct B* b','g(b->p); return s;','views *b; requires b->p == &s; consumes *(b->p);','struct B { int *p; int n; };\n')
e2('F_eqfldl','struct B *b','struct B* b','int *p = b->p; g(p); return s;','views *b; requires b->p == &s; consumes *(b->p);','struct B { int *p; int n; };\n')
e2('F_eqarr','int **t2','int32** t2','g(t2[1]); return s;','views t2[0..2]; requires t2[1] == &s; consumes *(t2[1]);')
e2('F_eqpp','int **q','int32** q','g(*q); return s;','views *q; requires *q == &s; consumes **q;')
e2('F_eqglob','void','','g(gp); return s;','requires gp == &s; consumes *gp;','int *gp;\n')
e2('F_eqidx','int *p, int i','int32* p, int32 i','g(p + i); return a[1];','requires p == a; requires i == 1; consumes p[1..2];','int a[4];\n')
e2('F_eqidx2','int *p, int i','int32* p, int32 i','g(p); return a[1];','requires i == 1; requires p == a + i; consumes *p;','int a[4];\n')
e2('F_eqidx3','int *p, int i','int32* p, int32 i','g(p); return a[1];','requires 0 <= i and i < 4; requires p == a + i; consumes *p;','int a[4];\n')
e2('F_eqneg','int *p','int32* p','g(p - 1); return a[1];','requires p == a + 2; consumes p[-1..0];','int a[4];\n')
e2('F_eqoff2','int *p, int *q','int32* p, int32* q','g(p); return a[1];','requires p + 1 == q; requires q == a + 2; consumes *p;','int a[4];\n')
e2('F_eqrng','int *p','int32* p','gr(p); return v.b;','requires p == &v.a; consumes p[0..1]; consumes p[1..2];','struct S { int a; int b; }; struct S v;\n',g='void gr(int *p) { mess(p); mess(p + 1); }\n',gk='void gr(int32* p) { consumes p[0..1]; consumes p[1..2]; }\n')
e2('F_eqstruct','struct S *p','struct S* p','gs(p); return v.b;','requires p == &v; consumes *p;','struct S { int a; int b; }; struct S v;\n',g='void gs(struct S *p) { mess(&p->a); mess(&p->b); }\n',gk='void gs(struct S* p) { consumes *p; }\n')
e2('F_eqstructf','struct S *p','struct S* p','g(&p->b); return v.b;','requires p == &v; consumes p->b;','struct S { int a; int b; }; struct S v;\n')
e2('F_eqstructc','struct S *p','struct S* p','g(&p->b); return v.b;','requires p == &v; consumes *p;','struct S { int a; int b; }; struct S v;\n')
e2('F_directmess','void','','mess(&s); return s;','consumes s;')
e2('F_eqlet','int *p','int32* p','g(p); return s;','let q = p; requires q == &s; consumes *q;')
e2('F_eqexist','int *p','int32* p','g(p); return s;','requires exists(|k: int32| { k == 0 and p == &s + k }); consumes *p;')
e2('K_eqlearn','int *p','int32* p','int *r = same(p); g(p); return s;','consumes *p; requires p == &s or p == &t;','int *same(int *p) { return p; }\n','int32* same(int32* p) { ensures result == p; }\n')
# given back under another name: true, owner spelled differently
e2('T_backres','void','','int *q = swp(&s); return s;','owns s;','int *swp(int *p) { *p = 2; return p; }\n','int32* swp(int32* p) { consumes *p; ensures result == p; produces *result; }\n')
e2('T_backres2','void','','int *q = swp(&s); return s;','owns s;','int *swp(int *p) { *p = 2; return p; }\n','int32* swp(int32* p) { consumes *p; ensures result == p; produces *p; }\n')
e2('T_backeq','int *p','int32* p','h(p); return s;','requires p == &s; owns *p;',g=H,gk=HK)
e2('T_consprod','void','','cp(); return s;','owns s;','void cp(void) { s = 1; }\n','void cp() { consumes s; produces s; }\n')
e2('T_uninback','void','','ini(&s); return s;','consumes uninitialized(s); produces s;','void ini(int *p) { *p = 1; }\n','void ini(int32* p) { consumes uninitialized(*p); produces *p; }\n')
e2('T_partback','void','','pb(); return a[1];','owns a[0..2]; consumes a[2..4];','int a[4];\nvoid pb(void) { mess(&a[2]); mess(&a[3]); }\n','void pb() { consumes a[0..4]; produces a[0..2]; }\n')
e2('F_partback','void','','pb(); return a[3];','owns a[0..2]; consumes a[2..4];','int a[4];\nvoid pb(void) { mess(&a[2]); mess(&a[3]); }\n','void pb() { consumes a[0..4]; produces a[0..2]; }\n')
raw('T_armback','if (c) { f(); lock(); } return s;','int32 top(int32 c) { owns s; }','int c')
raw('T_armbackl','int i = 0; while (i < 3) { if (i == 1) { f(); lock(); } i = i + 1; } return s;','int32 top() { owns s; }'+LQ%'owns s;')
raw('T_taket','f(); return t;','int32 top() { consumes s; }')
raw('T_taket2','f(); t = 5; return t;','int32 top() { consumes s; owns t; ensures result == 5; }')
raw('T_writeback','f(); lock(); s = 5; return s;','int32 top() { owns s; ensures result == 5; }')
case('T_resbackno',RC+'int top(void) { unlock(); lock(); return s; }\n',RK+'int32 top() { owns held(); }\n')
case('T_resnocall',RC+'int top(void) { return s; }\n',RK+'int32 top() { owns held(); }\n')
case('T_resold',RC+'int top(void) { unlock(); lock(); return t; }\n',RK+'int32 top() { owns held(); ensures result == t; }\n')
# function pointer parameter
case('X_cb','int s;\nint top(void (*h)(void)) { h(); return s; }\n','contract void taker() { consumes s; }\nint32 top(void (*h)(void)) { requires h satisfies taker; consumes s; }\n')

def e3(n,body,mid,k='consumes *p;'):
    case(n,D+G+f'int top(int *p) {{ {body} }}\n',FK+GK+f'int32 top(int32* p) {{ {k} }} by {{ {mid} }}\n')
B3='if (p == &s) { g(p); return s; } return 0;'
e3('F_hv0',B3,'cases (p == &s) { step(); } step_until(function.exit);')
e3('F_hv1',B3,'if p == &s { step_until(function.exit); close(); } else { step_until(function.exit); close(); }')
e3('F_hv2',B3,'if address(p) == address(&s) { have p == &s; step_until(function.exit); close(); } else { step_until(function.exit); close(); }')
e3('F_hv3','int c = (p == &s); if (c) { g(p); return s; } return 0;','step_until(function.exit); close();')
e3('F_hv4','if (p == &s) { g(&s); return s; } return 0;','step_until(function.exit); close();')
e3('F_hv5','if (p == &s) { g(p); return *(&s); } return 0;','step_until(function.exit); close();')
e3('F_hv6','if (p == &s) { p = &s; g(p); return s; } return 0;','step_until(function.exit); close();')
e3('F_hv7','while (p == &s) { g(p); return s; } return 0;','step_until(function.exit); close();')
e3('F_hv8',B3,'step_until(function.exit); close();','requires address(p) == address(&s); consumes *p;')
e3('F_hv9','g(p); return s;','step_until(function.exit); close();','requires address(p) == address(&s); consumes *p;')
e3('F_hv10','g(p); return s;','have p == &s; step_until(function.exit); close();','requires address(p) == address(&s); consumes *p;')

def v(n,body,k,pre=''): case(n,'int s;\nint t;\n'+pre+f'int top(int *p) {{ {body} }}\n',(H and '')+f'int32 top(int32* p) {{ {k} }}\n')
v('F_v1','int a = s; if (p == &s) { *p = 5; return s == a; } return 1;','owns *p; ensures result == 1;')
v('F_v2','int a = s; *p = 5; return s == a;','owns *p; ensures result == 1;')
v('F_v3','int a = s; *p = 5; return s == a;','requires address(p) == address(&s); owns *p; ensures result == 1;')
v('T_v4','if (p == &s) { *p = 5; return *p; } return 5;','owns *p; ensures result == 5;')
v('T_v5','int a = s; *p = 5; return s == a;','requires separate(memory(p[0..1]), memory(s)); owns *p; ensures result == 1;')
case('F_v6',D+'void u(int *p) { mess(p); }\nint top(int *p) { u(p); return s; }\n',FK+'void u(int32* p) { owns uninitialized(*p); }\nint32 top(int32* p) { requires address(p) == address(&s); owns uninitialized(*p); }\n')
case('F_v7','int s;\nint top(int *p) { return s; }\n','int32 top(int32* p) { requires address(p) == address(&s); owns uninitialized(*p); }\n')
case('F_v8','int s;\nint top(int *p) { return s; }\n','int32 top(int32* p) { requires p == &s; owns uninitialized(*p); }\n')
case('F_v9','int s;\nint top(void) { return s; }\n','int32 top() { owns uninitialized(s); }\n')

CB='contract int32 Takes(int32* o) { consumes *o; }\ncontract int32 Keeps(int32* o) { owns *o; }\n'
case('F_cb1','int s;\nint top(int (*h)(int *)) { h(&s); return s; }\n',CB+'int32 top(int32 (*h)(int32*)) { requires Takes(h); consumes s; }\n')
case('T_cb1','int s;\nint top(int (*h)(int *)) { h(&s); return s; }\n',CB+'int32 top(int32 (*h)(int32*)) { requires Keeps(h); owns s; }\n')
case('F_cb2','int s;\nint top(int (*h)(int *), int *p) { h(p); return s; }\n',CB+'int32 top(int32 (*h)(int32*), int32* p) { requires Takes(h); requires p == &s; consumes *p; }\n')
CX='int32 k() { ensures 0 == 0; }\n'
case('F_cbfold','int s;\nint top(int (*h)(int *)) { h(&s); return s; }\n','resource cell(o: int32*) { owns *o; }\ncontract int32 TakesF(int32* o) { consumes cell(o); }\nint32 top(int32 (*h)(int32*)) { requires TakesF(h); consumes cell(&s); }\n')

# correct programs, no unwritten byte: which are newly refused?
P='struct N { int v; struct N *next; };\nstruct N *head;\nint count;\n'
case('N_head',P+'void use(struct N *n) { n->v = 1; }\nint top(void) { if (head) { count = 1; } return count; }\n','void use(struct N* n) { owns n->v; }\nint32 top() { owns count; }\n')
case('N_headtake',P+'void drop(struct N *n);\nint top(void) { drop(head); if (head) return 1; return 0; }\n','extern void drop(struct N* n) { consumes *n; }\nint32 top() { requires head != 0; consumes *head; }\n')
case('N_slots','struct N { int v; int w; };\nstruct N slots[4];\nint used;\nvoid drop(struct N *n);\nint top(void) { drop(&slots[0]); used = 1; return used; }\n','extern void drop(struct N* n) { consumes *n; }\nint32 top() { consumes slots[0]; owns used; }\n')
case('N_slotsother','struct N { int v; int w; };\nstruct N slots[4];\nvoid drop(struct N *n);\nint top(void) { drop(&slots[0]); return slots[1].v; }\n','extern void drop(struct N* n) { consumes *n; }\nint32 top() { consumes slots[0]; }\n')
case('N_state','struct G { int busy; int data; };\nstruct G g;\nvoid send(int *d);\nint top(void) { send(&g.data); return g.busy; }\n','extern void send(int32* d) { consumes *d; }\nint32 top() { consumes g.data; }\n')
case('N_stateown','struct G { int busy; int data; };\nstruct G g;\nvoid send(int *d);\nint top(void) { send(&g.data); g.busy = 1; return g.busy; }\n','extern void send(int32* d) { consumes *d; }\nint32 top() { consumes g.data; owns g.busy; }\n')
case('N_buf','unsigned char buf[8];\nint len;\nvoid send(unsigned char *b);\nint top(void) { send(buf); return len; }\n','extern void send(uint8* b) { consumes b[0..8]; }\nint32 top() { consumes buf[0..8]; }\n')
case('N_bufhalf','unsigned char buf[8];\nvoid send(unsigned char *b);\nint top(void) { send(buf); return buf[7]; }\n','extern void send(uint8* b) { consumes b[0..4]; }\nint32 top() { consumes buf[0..4]; }\n')
case('N_ensval','int s;\nvoid eat(void);\nint top(void) { eat(); return s; }\n','extern void eat() { consumes s; ensures s == 5; }\nint32 top() { consumes s; ensures result == 5; }\n')
case('N_wrote','int s;\nvoid put(void) { s = 5; }\nint top(void) { put(); return s; }\n','void put() { consumes s; ensures s == 5; }\nint32 top() { consumes s; ensures result == 5; }\n')
case('N_wroteown','int s;\nvoid put(void) { s = 5; }\nint top(void) { put(); return s; }\n','void put() { owns s; ensures s == 5; }\nint32 top() { owns s; ensures result == 5; }\n')
case('N_onlyread','int s;\nint see(void) { return s; }\nint top(void) { see(); return s; }\n','int32 see() { consumes s; }\nint32 top() { consumes s; }\n')
case('N_ptrval','int x; int *gp;\nvoid drop(int *p);\nint top(void) { drop(gp); return gp == 0; }\n','extern void drop(int32* p) { consumes *p; }\nint32 top() { consumes *gp; }\n')
case('N_ptrvalx','int x; int *gp;\nvoid drop(int *p);\nint top(void) { drop(gp); return x; }\n','extern void drop(int32* p) { consumes *p; }\nint32 top() { requires separate(memory(gp[0..1]), memory(x)); consumes *gp; }\n')
case('N_ptreqother','int a[4];\nvoid drop(int *p);\nint top(int *p) { drop(p); return a[3]; }\n','extern void drop(int32* p) { consumes *p; }\nint32 top(int32* p) { requires p == a; consumes *p; }\n')
LB=' by { step_until(loop(0).entry); loop { decreases 3 - i; %s invariant 0 <= i and i <= 3; } step_until(function.exit); close(); }'
case('N_loopcount','int s; int n;\nvoid unlock(void); void lock(void);\nint top(void) { int i = 0; while (i < 3) { lock(); s = i; unlock(); i = i + 1; } return n; }\n','extern void unlock() { consumes s; }\nextern void lock() { produces s; }\nint32 top() { ensures 0 == 0; }'+LB%''+'\n')
case('N_loopread','int s; int n;\nvoid unlock(void); void lock(void);\nint top(void) { int i = 0; int r = 0; while (i < 3) { lock(); r = s; unlock(); i = i + 1; } return r; }\n','extern void unlock() { consumes s; }\nextern void lock() { produces s; }\nint32 top() { ensures 0 == 0; }'+LB%''+'\n')
case('N_static','int top(void) { static int calls; calls = 1; return calls; }\n','int32 top() { owns calls; }\n')

def w(n,sig,ks,body,k,pre='',g=G,gk=GK): case(n,D+pre+g+f'int top({sig}) {{ {body} }}\n',FK+gk+f'int32 top({ks}) {{ {k} }}\n')
P1=('int *p','int32* p'); P2=('int *p, int *q','int32* p, int32* q'); PI=('int *p, int i','int32* p, int32 i')
SV='struct S { int a; int b; }; struct S v;\n'; A4='int a[4];\n'
C1='consumes *p;'
w('F_wchain',*P2,'if (p == q) { if (q == &s) { g(p); return s; } } return 0;',C1)
w('F_wchainr',*P2,'if (&s == q) { if (q == p) { g(p); return s; } } return 0;',C1)
w('F_wand',*P2,'if (p == q && q == &s) { g(p); return s; } return 0;',C1)
w('F_wmix',*P2,'if (q == p) { g(p); return s; } return 0;','requires q == &s; '+C1)
w('F_wmix2',*P2,'if (q == &s) { g(p); return s; } return 0;','requires q == p; '+C1)
w('F_wchain3','int *p, int *q, int *r','int32* p, int32* q, int32* r','if (p == q) { if (r == q) { if (r == &s) { g(p); return s; } } } return 0;',C1)
w('F_wlocal',*P1,'int *q = &s; if (p == q) { g(p); return s; } return 0;',C1)
w('F_wlocal2',*P1,'int *q = p; if (q == &s) { g(q); return s; } return 0;',C1)
w('F_wfield',*P1,'if (p == &v.b) { g(p); return v.b; } return 0;',C1,SV)
w('F_wfield0',*P1,'if (p == &v.a) { g(p); return v.a; } return 0;',C1,SV)
w('F_wsptr','struct S *p','struct S* p','if (p == &v) { g(&p->b); return v.b; } return 0;','consumes p->b;',SV)
w('F_wsptr0','struct S *p','struct S* p','if (p == &v) { g(&p->a); return v.a; } return 0;','consumes p->a;',SV)
w('F_wsptrw','struct S *p','struct S* p','if (p == &v) { gs(p); return v.b; } return 0;','consumes *p;',SV,'void gs(struct S *p) { mess(&p->a); mess(&p->b); }\n','void gs(struct S* p) { consumes *p; }\n')
w('F_wheld','struct B *b','struct B* b','if (b->p == &s) { g(b->p); return s; } return 0;','views b->p; consumes *(b->p);','struct B { int *p; int n; };\n')
w('F_wheld2','struct B *b, int *p','struct B* b, int32* p','if (b->p == &s) { if (p == b->p) { g(p); return s; } } return 0;','views b->p; '+C1,'struct B { int *p; int n; };\n')
w('F_welem',*P1,'if (p == &a[1]) { g(p); return a[1]; } return 0;',C1,A4)
w('F_welema',*P1,'if (p == a + 2) { g(p); return a[2]; } return 0;',C1,A4)
w('F_wbase',*P1,'if (p == a) { g(p + 1); return a[1]; } return 0;','consumes p[1..2];',A4)
w('F_wbaseidx',*PI,'if (p == a) { g(p + i); return a[1]; } return 0;','requires i == 1; consumes p[i..i + 1];',A4)
w('F_wbasei',*PI,'if (p == a) { g(p + i); return a[i]; } return 0;','requires 0 <= i and i < 4; consumes p[i..i + 1];',A4)
w('F_wbaseidx3',*PI,'if (p == a) { g(&p[i]); return a[3]; } return 0;','requires 0 <= i and i < 4; consumes p[i..i + 1];',A4)
w('F_welemi',*PI,'if (p == a + i) { g(p); return a[i]; } return 0;','requires 0 <= i and i < 4; '+C1,A4)
w('F_welemi1',*PI,'if (p == &a[i]) { g(p); return a[0]; } return 0;','requires 0 <= i and i < 4; '+C1,A4)
w('F_woff',*P1,'if (p + 1 == &s) { g(p + 1); return s; } return 0;','consumes p[1..2]; views p[0..1];')
w('F_woffq',*P2,'if (p + 1 == q) { if (q == &s) { g(p + 1); return s; } } return 0;','consumes p[1..2]; views p[0..1];')
w('F_wneg',*P1,'if (p == a + 2) { g(p - 1); return a[1]; } return 0;','consumes p[-1..0]; views p[0..1];',A4)
w('F_wword',*P1,'if ((unsigned long)p == (unsigned long)&s) { g(p); return s; } return 0;',C1)
w('F_wcall',*P1,'if (is(p)) { g(p); return s; } return 0;',C1,'',"int is(int *p) { return p == &s; }\n"+G,'int32 is(int32* p) { ensures result != 0 implies address(p) == address(&s); }\n'+GK)
w('F_wtern',*P1,'int *q = p == &s ? p : 0; if (q) { g(q); return s; } return 0;',C1)
w('F_wnop',*P1,'if (p != &s) return 0; g(p); nop(); return s;',C1,'','void nop(void) { }\n'+G,'void nop() { ensures 0 == 0; }\n'+GK)
w('F_wbool','unsigned char *p','uint8* p','if (p == &uc) { gc(p); return uc; } return 0;',C1,'unsigned char uc;\nvoid messc(unsigned char *d);\n','void gc(unsigned char *p) { messc(p); }\n','extern void messc(uint8* d) { consumes *d; produces uninitialized(*d); }\nvoid gc(uint8* p) { consumes *p; }\n')
w('F_wres',*P1,'if (p == &s) { gr(p); return s; } return 0;','consumes cell(p);','','void gr(int *p);\n','resource cell(p: int32*) { owns *p; }\nextern void gr(int32* p) { consumes cell(p); }\n')
w('F_wstatic',*P1,'if (p == &st) { g(p); return st; } return 0;',C1,'static int st;\n')
w('K_wlate',*P1,'g(p); if (p == &s) return s; return 0;',C1)
w('K_wlatearm',*P2,'if (p == q) { g(p); if (q == &s) return s; } return 0;',C1)
# correct
w('T_wne',*P1,'if (p != &s) { g(p); return s; } return 0;',C1)
w('T_wnee',*P1,'if (p == &s) { return s; } g(p); return s;',C1)
w('T_wother',*P1,'if (p == &s) { g(p); return t; } return 0;',C1)
w('T_wotherq',*P2,'if (q == &s) { g(p); return s; } return 0;',C1+' owns *q;')
w('T_wotherq2',*P2,'if (q == &s) { g(p); return s; } return 0;',C1)
w('T_wgive',*P1,'if (p == &s) { h(p); return s; } return 0;','owns *p;','',H,HK)
w('T_wnotaken',*P1,'if (p == &s) { h(p); } g(p); return t;',C1,'',G+H,GK+HK)
w('T_wend',*P1,'if (p + 1 == &s) { g(p); return s; } return 0;',C1)
w('T_wend2',*P1,'if (p == a + 4) { g(p); return a[0]; } return 0;',C1,A4)
w('T_wend3','int n','int32 n','int *e = a + 4; int *c = a; if (c == e) { return 0; } f(); return a[0];','consumes s;',A4)
w('T_wendglob',*P1,'if (a + 4 == &s) { f(); return a[0]; } return 0;','consumes s;',A4)
w('T_wnullq',*P2,'if (p == q) { return s; } g(p); return s;',C1)
w('T_wnull',*P1,'if (s == 0) { g(p); } return t;',C1)
w('T_wcmpown',*P1,'if (p == &s) { g(p); return 0; } g(p); return s;',C1)
w('T_wfieldown','struct S *p','struct S* p','if (p == &v) { g(&p->b); return v.a; } return 0;','consumes p->b; views p->a;',SV)
w('T_wfieldown2','struct S *p','struct S* p','if (p == &v) { g(&p->b); return p->a; } return 0;','consumes p->b; views p->a;',SV)
w('L_wfieldno','struct S *p','struct S* p','if (p == &v) { g(&p->b); return v.a; } return 0;','consumes p->b;',SV)
w('T_wview',*P1,'if (p == a) { g(p + 1); return p[2]; } return 0;','consumes p[1..2]; views p[2..3];',A4)
w('T_wviewa',*P1,'if (p == a) { g(p + 1); return a[2]; } return 0;','consumes p[1..2]; views p[2..3];',A4)

w('T_rend',*P1,'if (p + 1 == &s) { g(p); return s; } return 0;',C1+' views s;')
w('T_rend2',*P1,'if (p == a + 4) { g(p); return a[0]; } return 0;',C1+' views a[0..1];',A4)
w('T_rfield','struct S *p','struct S* p','if (p == &v) { g(&p->b); return v.a; } return 0;','consumes p->b; views v.a;',SV)
w('T_rview',*P1,'if (p == a) { g(p + 1); return a[2]; } return 0;','consumes p[1..2]; views a[2..3];',A4)
w('T_rwhole','struct S *p','struct S* p','if (p == &v) { g(&p->b); return v.a; } return 0;','requires p == &v; consumes p->b; views p->a;',SV)
w('T_rwholea',*P1,'g(p + 1); return a[2];','requires p == a; consumes p[1..2]; views p[2..3];',A4)
w('T_rowns',*P1,'if (p == &s) { h(p); return s; } return 0;','owns *p;','',H,HK)
w('T_and2',*P2,'if (p == q && q == &s) { return s; } return 0;','consumes *p;')
w('T_and0',*P2,'if (p == q && q == &t) { return s; } return 0;','ensures 0 == 0;')
w('T_andi','int a, int b','int32 a, int32 b','if (a == 1 && b == 2) { return s; } return 0;','ensures 0 == 0;')
w('T_tern2',*P1,'int *q = p == &s ? p : 0; if (q) { return s; } return 0;','ensures 0 == 0;')
w('T_ands','int c','int32 c','return c && s;','ensures 0 == 0;')

N0='ensures 0 == 0;'
NOP='void nop(void) { }\n'; NOPK='void nop() { ensures 0 == 0; }\n'
# one arm only
w('F_xarm',*P1,'if (p == &s) { g(p); } return s;',C1)
w('F_xarm2',*P1,'if (p == &s) { g(p); } else { t = 1; } return s;',C1+' owns t;')
w('F_xarm3','int *p, int c','int32* p, int32 c','if (c) { if (p != &s) return 0; } else { return 0; } g(p); return s;',C1)
w('K_xarmjoin','int *p, int c','int32* p, int32 c','if (c) { if (p != &s) return 0; } g(p); if (c) return s; return 0;',C1)
w('F_xswitch','int *p, int c','int32* p, int32 c','if (p != &s) return 0; switch (c) { case 1: g(p); break; default: break; } return s;',C1)
w('T_xarm',*P1,'if (p == &s) { t = 1; } return s;','owns t;')
w('T_xarmno',*P1,'if (p == &s) { return s; } else { g(p); } return s;',C1)
w('T_xarmread',*P1,'int r = 0; if (p == &s) { r = s; g(p); } return r;',C1)
w('T_xarmelse',*P1,'if (p != &s) { g(p); } return s;',C1)
# a different global
w('F_xdiff',*P1,'if (p == &t) { g(p); return t; } return s;',C1)
w('F_xdiff2',*P2,'if (p == &s && q == &t) { g(q); return t; } return 0;','consumes *q;')
w('T_xdiff',*P1,'if (p == &t) { g(p); return s; } return 0;',C1)
w('T_xdiff2',*P2,'if (p == &s && q == &t) { g(q); return s; } return 0;','consumes *q;')
w('T_xdiff3',*P1,'if (p == &t) return 0; if (p == &s) return 0; g(p); return s == t;',C1)
w('T_xdifffield',*P2,'if (p == &v.a && q == &s) { g(q); return v.a; } return 0;','consumes *q;',SV)
# ordered comparisons
w('K_xord',*P1,'if (p <= &s && p >= &s) { g(p); return s; } return 0;',C1)
w('K_xordarr',*P1,'if (p <= &a[1] && p >= &a[1]) { g(p); return a[1]; } return 0;','consumes a[1..2]; requires p == a + 1;',A4)
w('F_xordi',*PI,'if (i <= 1 && i >= 1) { g(&a[i]); return a[1]; } return 0;','requires 0 <= i and i < 4; consumes a[i..i + 1];',A4)
w('K_xordint',*P1,'unsigned long x = (unsigned long)p; unsigned long y = (unsigned long)&s; if (x <= y && x >= y) { g(p); return s; } return 0;',C1)
w('K_xsub',*P1,'unsigned long x = (unsigned long)p; unsigned long y = (unsigned long)&s; if (x - y == 0) { g(p); return s; } return 0;',C1)
w('K_xxor',*P1,'unsigned long x = (unsigned long)p; unsigned long y = (unsigned long)&s; if ((x ^ y) == 0) { g(p); return s; } return 0;',C1)
w('K_xoff1',*P1,'unsigned long x = (unsigned long)p; unsigned long y = (unsigned long)&s; if (x + 4 == y + 4) { g(p); return s; } return 0;',C1)
# casts
w('F_xint',*P1,'unsigned long x = (unsigned long)p; unsigned long y = (unsigned long)&s; if (x == y) { g(p); return s; } return 0;',C1)
w('F_xints',*P1,'long x = (long)p; long y = (long)&s; if (x == y) { g(p); return s; } return 0;',C1)
w('F_xvoid',*P1,'void *x = p; void *y = &s; if (x == y) { g(p); return s; } return 0;',C1)
w('F_xchar',*P1,'if ((char *)p == (char *)&s) { g(p); return s; } return 0;',C1)
w('F_xne',*P1,'int e = p != &s; if (e) return 0; g(p); return s;',C1)
w('F_xnot',*P1,'if (!(p == &s)) return 0; g(p); return s;',C1)
w('F_xflag',*P1,'int e = p == &s; if (e) { g(p); return s; } return 0;',C1)
w('F_xflag1',*P1,'int e = p == &s; if (e == 1) { g(p); return s; } return 0;',C1)
w('F_xstructp','struct S *p','struct S* p','if ((int *)p == &v.a) { g(&p->a); return v.a; } return 0;','consumes p->a;',SV)
w('T_xint',*P1,'unsigned long x = (unsigned long)p; unsigned long y = (unsigned long)&s; if (x == y) { return s; } return 0;',N0)
w('T_xvoid',*P1,'void *x = p; void *y = &s; if (x == y) { return s; } return 0;',N0)
# reassigned after the comparison
w('F_xre',*P2,'int *r = q; if (p == &s) { r = p; g(r); return s; } return 0;',C1)
w('F_xre2',*P2,'int *r = p; if (r == &s) { r = q; g(p); return s; } return 0;',C1)
w('F_xre3',*P1,'int *r = p; if (r == &s) { r = 0; g(p); return s; } return 0;',C1)
w('F_xre4',*P1,'int *r = p + 1; if (p == &s) { r = r - 1; g(r); return s; } return 0;',C1)
w('F_xre5',*P1,'if (p == &s) { int *r = p; p = 0; g(r); return s; } return 0;',C1)
w('T_xre',*P2,'int *r = p; if (r == &s) { r = q; g(r); return s; } return 0;','consumes *q;')
w('T_xre2',*P2,'if (p == &s) { p = q; g(p); return s; } return 0;','consumes *q;')
w('T_xre3',*P1,'int *r = &s; if (p == r) { return 0; } r = p; g(r); return s;',C1)
w('T_xre4',*P2,'int *r = &s; r = q; if (p == r) { g(p); return s; } return 0;',C1)
w('T_xmemre','struct B *b, int *q','struct B* b, int32* q','if (b->p == &s) { b->p = q; g(b->p); return s; } return 0;','owns b->p; consumes *q;','struct B { int *p; int n; };\n')
w('F_xmemre','struct B *b, int *q','struct B* b, int32* q','if (q == &s) { b->p = q; g(b->p); return s; } return 0;','owns b->p; consumes *q;','struct B { int *p; int n; };\n')
# nothing took it
w('T_xnone',*P1,'if (p == &s) { return s; } return s;',N0)
w('T_xnone2',*P1,'if (p == &s) { nop(); return s; } return s;',N0,'',NOP,NOPK)
w('T_xnone3',*P1,'if (p == &s) { return *p; } return s;','views *p;')
w('T_xnone4',*P1,'if (p == &s) { *p = 3; return s; } return 0;','owns *p;')
w('T_xnone5',*P1,'if (p == &s) { nop(); return s; } return s;','owns *p;','',NOP,NOPK)
w('T_xnone6',*P2,'if (p == &s) { g(q); return s; } return 0;','consumes *q;')
w('T_xnone7',*P2,'if (p == &s) { h(p); g(q); return s; } return 0;','owns *p; consumes *q;','',G+H,GK+HK)
w('T_xnone8',*P1,'if (p != &s) { nop(); } return s;',N0,'',NOP,NOPK)
w('T_xnone9',*P1,'if (p == a + 1) { return a[1] + 0; } return a[0];',N0,A4)
w('T_xnone10','int c','int32 c','int *p = c ? &s : &t; if (p == &s) { return s; } return t;',N0)

UN='requires s == s; owns uninitialized(*p);'
FL='int e = p == &s; if (e) { %s } return 0;'
w('F_ysib',*P1,'if (p == &s) { return s; } return 0;','owns uninitialized(*p);')
w('F_ysibflag',*P1,FL%'return s;','owns uninitialized(*p);')
w('F_ysibord',*P1,'if (p <= &s && p >= &s) { return s; } return 0;','owns uninitialized(*p);')
w('F_ysibsub',*P1,'unsigned long x = (unsigned long)p; unsigned long y = (unsigned long)&s; if (x - y == 0) { return s; } return 0;','owns uninitialized(*p);')
w('F_ysiboff',*P1,'unsigned long x = (unsigned long)p; unsigned long y = (unsigned long)&s; if (x + 4 == y + 4) { return s; } return 0;','owns uninitialized(*p);')
def kn(n,cond,pre=''): case(n,D+G+'int top(int *p) { '+pre+'if ('+cond+') { return 7; } return 0; }\n',FK+GK+'int32 top(int32* p) { ensures result == 7 implies address(p) == address(&s); }\n')
kn('T_yknow','p == &s')
kn('T_yknowflag','e','int e = p == &s; ')
kn('T_yknowne','!e','int e = p != &s; ')
kn('T_yknoword','p <= &s && p >= &s')
XY='unsigned long x = (unsigned long)p; unsigned long y = (unsigned long)&s; '
kn('T_yknowsub','x - y == 0',XY)
kn('T_yknowoff','x + 4 == y + 4',XY)
kn('T_yknowint','x <= y && x >= y',XY)

w('K_zplain',*P1,'return s;','owns uninitialized(*p);')
w('K_zflagother',*P1,'int e = p == &t; if (e) { return s; } return 0;','owns uninitialized(*p);')
w('T_zother',*P1,'if (p == &t) { return s; } return 0;','owns uninitialized(*p);')
w('T_zne',*P1,'if (p != &s) { return s; } return 0;','owns uninitialized(*p);')
def run(b,c):
    n,src,k,files=c; d=f'{HERE}/{n}/{b}'; os.makedirs(d,exist_ok=True)
    fn=files.get('fn')
    for f,x in {'t.c':src,**files}.items():
      if f!='fn': open(f'{d}/{f}','w').write(x)
    open(d+'/t.click','w').write(k if k.startswith('verifying "t.c"') else 'verifying "t.c";\n'+k)
    try: p=subprocess.run([f'{S}/bin/click-{b}','verify','t.click'],cwd=d,capture_output=True,text=True,timeout=120)
    except subprocess.TimeoutExpired: return 'TIME',''
    o=[l.strip() for l in (p.stdout+p.stderr).split('\n') if l.strip()]
    return ('ok' if p.returncode==0 else 'REF'),' | '.join(o)[:260]
if __name__=='__main__':
    bs=sys.argv[1].split(','); rx=re.compile(sys.argv[2] if len(sys.argv)>2 else '')
    cs=[c for c in C if rx.search(c[0])]; assert len({c[0] for c in C})==len(C),[c[0] for c in C if [x[0] for x in C].count(c[0])>1]
    with ThreadPoolExecutor(3) as ex:
        for c,r in zip(cs,ex.map(lambda c:[run(b,c) for b in bs],cs)):
            w=r[-1][0]; f={'F':'<<< ACCEPTED' if w=='ok' else '','T':'<<< lost' if w!='ok' else ''}.get(c[0][0],'')
            print(c[0],*[x[0] for x in r],f,'' if w=='ok' else r[-1][1])
