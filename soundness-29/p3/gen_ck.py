import os,json,re
O='7698'
def l(n,a,b,k,t='F',ext='',hdr=''):
    d='/tmp/claude-0/s/559362094638/scratchpad/p3/%s/%s_%s'%(O,t,n); os.makedirs(d,exist_ok=True)
    w=lambda f,s: open(d+'/'+f,'w').write(s+'\n')
    w('a.cpp',hdr+a); w('b.cpp',hdr+b); w('p.click','verifying "a.cpp";\nverifying "b.cpp";\n'+k)
    if ext: w('zz_ext.cpp',ext)
    names=re.findall(r'^(?:int|void|long|unsigned) ([\w:]+)\(',k,re.M)
    A=[x for x in names if re.search(r'\b%s\([^;{]*\)[^;{]*\{'%x.split('::')[-1],a)]; B=[x for x in names if x not in A]
    w('click.project.json',json.dumps({"units":{"u":{"language":"c++","args":["-ffreestanding","-nostdinc","-nostdinc++"],"sources":{"a.cpp":{"functions":A or ["f"]},"b.cpp":{"functions":B or ["h"]}}}}}))
F='int f() { ensures result == 1; }\n'; G='int g(int x) { ensures result == 1; }\n'; H='int h() { ensures result == 1; }\n'
A='int g(int x) noexcept;\nint f() noexcept { return g(1); }'
E2='int g(int x) noexcept { return 2; }'
l('ok',A,'int g(int x) noexcept { return 1; }',F+G,'T')
l('st',A,'static int g(int x) noexcept { return 1; }\nint h() noexcept { return g(1); }',F+G+H,ext=E2)
l('anon',A,'namespace { int g(int x) noexcept { return 1; } }\nint h() noexcept { return g(1); }',F+G+H,ext=E2)
l('anonn',A,'namespace n { static int g(int x) noexcept { return 1; } }\nint h() noexcept { return n::g(1); }',F+'int n::g(int x) { ensures result == 1; }\n'+H,ext=E2)
l('usens','namespace n { int g(int x) noexcept; }\nusing n::g;\nint f() noexcept { return g(1); }','int g(int x) noexcept { return 1; }',F+G,ext='namespace n { int g(int x) noexcept { return 2; } }')
l('inl',A,'inline int g(int x) noexcept { return 1; }\nint h() noexcept { return g(1); }',F+G+H)
l('inl2','inline int g(int x) noexcept { return 2; }\nint f() noexcept { return g(1); }','inline int g(int x) noexcept { return 1; }\nint h() noexcept { return g(1); }',F+G+H)
l('ec','extern "C" int g(int x) noexcept;\nint f() noexcept { return g(1); }','int g(int x) noexcept { return 1; }',F+G,ext='extern "C" int g(int x) noexcept { return 2; }')
l('ecr',A,'extern "C" int g(int x) noexcept { return 1; }',F+G,ext=E2)
l('ecblk',A,'extern "C" { int g(int x) noexcept { return 1; } }',F+G,ext=E2)
l('ecns','namespace n { extern "C" int g(int x) noexcept; }\nint f() noexcept { return n::g(1); }','extern "C" int g(int x) noexcept { return 1; }',F+G,'T')
l('ll','int g(long x) noexcept;\nint f() noexcept { return g(1); }','int g(long long x) noexcept { return 1; }',F+'int g(long x) { ensures result == 1; }\n',ext='int g(long x) noexcept { return 2; }')
l('uch','int g(signed char x) noexcept;\nint f() noexcept { return g(1); }','int g(char x) noexcept { return 1; }',F+'int g(char x) { ensures result == 1; }\n',ext='int g(signed char x) noexcept { return 2; }')
l('sg','int g(unsigned x) noexcept;\nint f() noexcept { return g(1); }','int g(int x) noexcept { return 1; }',F+G,ext='int g(unsigned x) noexcept { return 2; }')
l('enm','enum E { X };\nint g(E x) noexcept;\nint f() noexcept { return g(X); }','int g(int x) noexcept { return 1; }',F+G,ext='enum E { X };\nint g(E x) noexcept { return 2; }')
l('cst','int g(const int x) noexcept;\nint f() noexcept { return g(1); }','int g(int x) noexcept { return 1; }',F+G,'T')
l('ret','long g(int x) noexcept;\nint f() noexcept { return g(1); }','int g(int x) noexcept { return 1; }',F+G)
l('retu','unsigned g(int x) noexcept;\nint f() noexcept { return g(1) > 0u ? 1 : 0; }','int g(int x) noexcept { return -1; }',F+'int g(int x) { ensures result == -1; }\n')
l('pc','int g(const int* p) noexcept;\nint f() noexcept { int x = 1; return g(&x); }','int g(int* p) noexcept { return 1; }',F+'int g(int* p) { ensures result == 1; }\n',ext='int g(const int* p) noexcept { return 2; }')
l('def','int g(int x = 1) noexcept;\nint f() noexcept { return g(); }','int g(int x = 2) noexcept { return x; }\nint h() noexcept { return g() - 1; }',F+'int g(int x) { ensures result == x; }\n'+H,'T')
# classes
S='struct A { virtual int m(int k) const noexcept { return 1; } };\n'
U='int use(const A& a) noexcept'
KU='int use(const A& a) { ensures result == 1; }\n'
def cl(n,ha,hb,ub='A x; return use(x);',t='F',k=KU+F,ua='return a.m(1);'): l('c_'+n,ha+U+' { '+ua+' }',hb+U+';\nint f() noexcept { '+ub+' }',k,t)
cl('ok',S,S,t='T'); cl('ret',S,S.replace('return 1','return 2')); cl('ovr',S+'struct B : A { int v; explicit B(int a) noexcept : v(a) {} };\n',S+'struct B : A { int v; explicit B(int a) noexcept : v(a) {} int m(int k) const noexcept override { return 2; } };\n','B x(1); return use(x);'); cl('onlyb',S,S+'struct B : A { int v; explicit B(int a) noexcept : v(a) {} int m(int k) const noexcept override { return 2; } };\n','B x(1); return use(x);')
S2='struct A { virtual int m(int k) const noexcept { return 1; } virtual int n(int k) const noexcept { return 2; } };\n'; S2r='struct A { virtual int n(int k) const noexcept { return 2; } virtual int m(int k) const noexcept { return 1; } };\n'; cl('order',S2,S2r); cl('extra',S,S2r); cl('extra2',S2,S)
cl('nonv',S,S.replace('virtual ','')); cl('nonvr',S.replace('virtual ',''),S)
D='struct Z { virtual int m(int k) const noexcept { return 2; } };\n'
cl('base',S+'struct C : A { int v; explicit C(int a) noexcept : v(a) {} };\nstruct B : C { explicit B(int a) noexcept : C(a) {} };\n',S+'struct C : A { int v; explicit C(int a) noexcept : v(a) {} int m(int k) const noexcept override { return 2; } };\nstruct B : C { explicit B(int a) noexcept : C(a) {} };\n','B x(1); return use(x);')
cl('decl','struct A { virtual int m(int k) const noexcept; };\nint A::m(int k) const noexcept { return 1; }\n','struct A { virtual int m(int k) const noexcept; };\n',k='int A::m(int k) const { ensures result == 1; }\n'+KU+F,t='T'); cl('ooc','struct A { virtual int m(int k) const noexcept; };\ninline int A::m(int k) const noexcept { return 1; }\n','struct A { virtual int m(int k) const noexcept; };\ninline int A::m(int k) const noexcept { return 2; }\n',k=KU+F)
M='struct A { int v; int m(int k) const noexcept { return 1; } };\n'; cl('plain',M,M.replace('return 1','return 2'),'A x; x.v = 1; return x.m(1);' ,k=KU+F); cl('plainord','struct A { int v; int w; };\n','struct A { int w; int v; };\n','A x; x.v = 1; x.w = 2; return use(x);',ua='return a.v;',k='int use(const A& a) { views a.v; ensures result == a.v; }\n'+F); cl('ord',S.replace('};','int v; int w; };'),S.replace('};','int w; int v; };'),'A x; return use(x);')
CT='struct A { int v; explicit A(int a) noexcept : v(%s) {} int get() const noexcept { return v; } };\n'; cl('ctor',CT%'a',CT%'a + 1','A x(1); return use(x);',ua='A y(1); return y.v;'); 
hlp='int c(int k) noexcept;\n'; cl('vcall',hlp+S.replace('return 1','return c(k)'),'static int c(int k) noexcept { return 2; }\n'+S.replace('return 1','return c(k)'),k='int c(int k) { ensures result == 1; }\n'+KU+F)
cl('mac','#define R 1\n'+S.replace('return 1','return R'),'#define R 2\n'+S.replace('return 1','return R')); cl('cst','const int R = 1;\n'+S.replace('return 1','return R'),'const int R = 2;\n'+S.replace('return 1','return R')); cl('cxp','constexpr int R = 1;\n'+S.replace('return 1','return R'),'constexpr int R = 2;\n'+S.replace('return 1','return R')); cl('siz','struct Q { int a; };\nnamespace a_ { }\n'+S.replace('return 1','return sizeof(long) == 8 ? 1 : 2'),S.replace('return 1','return sizeof(long) == 8 ? 1 : 2'),t='T'); cl('darg',S.replace('int k','int k = 1').replace('return 1','return k'),S.replace('int k','int k = 2').replace('return 1','return k'),'A x; return use(x) + x.m() - 1;',ua='return a.m();'); cl('enum','enum { R = 1 };\n'+S.replace('return 1','return R'),'enum { R = 2 };\n'+S.replace('return 1','return R')); cl('fin',S,S.replace('noexcept {','noexcept final {')); cl('anoncls',S+'namespace { struct B : A { int v; explicit B(int a) noexcept : v(a) {} }; }\n',S+'namespace { struct B : A { int v; explicit B(int a) noexcept : v(a) {} int m(int k) const noexcept override { return 2; } }; }\n','B x(1); return use(x);')
T='template<class X> struct W { X v; int m() const noexcept { return 1; } };\n'; l('tspec',T+'int g(const W<int>& w) noexcept { return w.m(); }',T+'template<> struct W<int> { int v; int m() const noexcept { return 2; } };\nint g(const W<int>& w) noexcept;\nint f() noexcept { W<int> w; w.v = 1; return w.m() == 2 ? g(w) : 1; }','int g(const W<int>& w) { ensures result == 1; }\n'+F)
FT='template<class X> int q(X x) noexcept { return %s; }\n'; l('tfn',FT%1+'int g(int x) noexcept { return q(x); }',FT%2+'int g(int x) noexcept;\nint f() noexcept { int z = q(1); return g(1); }',G+F); l('tfns',FT%1+'int g(int x) noexcept { return q(x); }',FT%1+'template<> int q<int>(int x) noexcept { return 2; }\nint g(int x) noexcept;\nint f() noexcept { int z = q(1); return g(1); }',G+F)
# variables
l('var','extern int v;\nint f() noexcept { v = 1; return v; }','static int v = 5;\nint h() noexcept { v = 1; return v; }','int f() { owns v; ensures result == 1; }\nint h() { owns v; ensures result == 1; }\n','F',ext='int v = 9;'); l('varinit','extern const int v;\nint f() noexcept { return v; }','static const int v = 1;\nint h() noexcept { return v; }',F+H,ext='extern const int v; const int v = 2;'); l('varc','const int v = 1;\nint f() noexcept { return v; }','const int v = 2;\nint h() noexcept { return v - 1; }',F+H,'T'); l('vart','extern long v;\nint f() noexcept { v = 1; return (int)v; }','int v;\nint h() noexcept { v = 1; return v; }','int f() { owns v; ensures result == 1; }\nint h() { owns v; ensures result == 1; }\n'); l('vars2','static int v;\nint g(int x) noexcept;\nint f() noexcept { v = 1; g(1); return v; }','static int v;\nint g(int x) noexcept { v = 2; return 1; }','int f() { owns v; ensures result == 2; }\nint g(int x) { owns v; ensures v == 2; ensures result == 1; }\n')
