import os
R='/tmp/claude-0/s/559362094638/scratchpad/p3/7752/'
def w(k,n,ac,acl,bc,bcl):
    d=R+k+'_'+n; os.makedirs(d,exist_ok=True)
    for f,s in (('a.c',ac),('p.c',bc),('a.click',acl),('p.click',bcl)): open(d+'/'+f,'w').write(s)
def c(n,a,b,spec='int32 k() { ensures result == 1; }',go='int go(void) { return k(); }',gs='int32 go() { ensures result == 1; }',pre=''):
    # F: b differs; T: b identical to a
    for k,bb in (('F',b),('T',a)):
        w(k,n,a+'\n','verifying "a.c";\n'+pre+spec+'\n',bb+'\n'+go+'\n','import "a.click";\nverifying "p.c";\n'+gs+'\n')
K='static int k(void) { return %s; }'
c('plain',K%1,K%2)
c('macro','#define N 1\n'+K%'N','#define N 2\n'+K%'N')
c('enum','enum { N = 1 };\n'+K%'N','enum { N = 2 };\n'+K%'N')
c('call','static int h(void) { return 1; }\n'+K%'h()','static int h(void) { return 2; }\n'+K%'h()')
c('call2','static int j(void) { return 1; }\nstatic int h(void) { return j(); }\n'+K%'h()','static int j(void) { return 2; }\nstatic int h(void) { return j(); }\n'+K%'h()')
c('fp','static int h(void) { return 1; }\nstatic int k(void) { int (*q)(void) = h; return q(); }','static int h(void) { return 2; }\nstatic int k(void) { int (*q)(void) = h; return q(); }')
c('sz','struct s { char a; };\n'+K%'sizeof(struct s)','struct s { int a; };\n'+K%'sizeof(struct s)')
c('szt','typedef char T;\n'+K%'sizeof(T)','typedef int T;\n'+K%'sizeof(T)')
c('szn','struct i { char a; }; struct s { struct i b; };\n'+K%'sizeof(struct s)','struct i { int a; }; struct s { struct i b; };\n'+K%'sizeof(struct s)')
c('cg','static const int G = 1;\n'+K%'G','static const int G = 2;\n'+K%'G')
c('ct','static const int G[2] = { 1, 5 };\n'+K%'G[0]','static const int G[2] = { 2, 5 };\n'+K%'G[0]')
c('ctx','const int G = 1;\n'+K%'G','extern const int G;\n'+K%'G')
c('str','static int k(void) { return "\\x01"[0]; }','static int k(void) { return "\\x02"[0]; }')
c('sl','static int k(void) { static const int n = 1; return n; }','static int k(void) { static const int n = 2; return n; }')
c('u8','typedef unsigned char T;\nstatic int k(void) { T x = 255; x = x + 2; return x; }','typedef int T;\nstatic int k(void) { T x = 255; x = x + 2; return x; }')
c('sign','typedef unsigned int T;\nstatic int k(void) { T x = 0; return x - 1 > 0; }','typedef int T;\nstatic int k(void) { T x = 0; return x - 1 > 0; }')
c('param','typedef unsigned char T;\nstatic int k(int v) { return (T)v == 0; }','typedef int T;\nstatic int k(int v) { return (T)v == 0; }','int32 k(int32 v) { requires v == 256; ensures result == 1; }','int go(void) { return k(256); }')
FO='struct s { int %s; int %s; };\nstatic int k(struct s *p) { p->a = 1; return 1; }'
c('ord',FO%('a','b'),FO%('b','a'),'int32 k(struct s* p) { owns *p; ensures result == 1; ensures ((p as (int32 *)))[0] == 1; }','int go(void) { struct s v; v.a = 0; v.b = 0; k(&v); return *(int *)&v; }')
c('csz','struct s { char a; };\nstatic int k(void) { return 1; }','struct s { int a; };\nstatic int k(void) { return 1; }','int32 k() { ensures result == sizeof(struct s); }','int go(void) { return k(); }','int32 go() { ensures result == 1; ensures result == sizeof(struct s); }')
c('cszt','typedef char T;\nstatic int k(void) { return 1; }','typedef int T;\nstatic int k(void) { return 1; }','int32 k() { ensures result == sizeof(T); }','int go(void) { return k(); }','int32 go() { ensures result == sizeof(T); }')
c('cenum','enum { N = 1 };\nstatic int k(void) { return 1; }','enum { N = 2 };\nstatic int k(void) { return 1; }','int32 k() { ensures result == N; }','int go(void) { return k(); }','int32 go() { ensures result == N; }')
c('ccg','static const int G = 1;\nstatic int k(void) { return 1; }','static const int G = 2;\nstatic int k(void) { return 1; }','int32 k() { ensures result == G; }','int go(void) { return k() == G; }')
c('ext','int e(void);\nstatic int k(void) { return e(); }','static int e(void) { return 2; }\nstatic int k(void) { return e(); }',pre='extern int32 e() { ensures result == 1; }\n')
c('ext2','int e(void);\nstatic int k(void) { return e(); }','int e(void) { return 2; }\nstatic int k(void) { return e(); }',pre='extern int32 e() { ensures result == 1; }\n')
c('nonst','int k(void) { return 1; }','int k(void) { return 2; }')
c('nonst2','int k(void) { return 1; }','static int k(void) { return 2; }')
c('inl','static inline int k(void) { return 1; }','static inline int k(void) { return 2; }')
c('decl','int k(void) { return 1; }','static int k(void);\nstatic int k(void) { return 2; }')
c('alias','static int real(void) { return 1; }\nint k(void) { return real(); }','int k(void) __attribute__((alias("other")));\nint other(void) { return 2; }')
c('loop','static int k(void) { int i = 0; for (int j = 0; j < 1; j++) i++; return i; }','static int k(void) { int i = 0; for (int j = 0; j < 2; j++) i++; return i; }')
c('vol','static int k(int *p) { *p = 1; return *p; }','static int k(volatile int *p) { *p = 1; return *p; }','int32 k(int32* p) { owns *p; ensures result == 1; }','int go(void) { int x = 0; return k(&x); }')
c('un','union s { char a; char b; };\nstatic int k(void) { return sizeof(union s); }','union s { char a; int b; };\nstatic int k(void) { return sizeof(union s); }')
c('al','struct s { char a; };\nstatic int k(void) { return _Alignof(struct s); }','struct s { char a; } __attribute__((aligned(2)));\nstatic int k(void) { return _Alignof(struct s); }')
c('gen','typedef char T;\nstatic int k(void) { T x = 0; return _Generic(x, char: 1, default: 2); }','typedef long T;\nstatic int k(void) { T x = 0; return _Generic(x, char: 1, default: 2); }')
c('off','struct s { char a; char b; };\nstatic int k(void) { return __builtin_offsetof(struct s, b); }','struct s { short a; char b; };\nstatic int k(void) { return __builtin_offsetof(struct s, b); }')
c('sw','enum { N = 1 };\nstatic int k(int v) { switch (v) { case N: return 1; } return 2; }','enum { N = 3 };\nstatic int k(int v) { switch (v) { case N: return 1; } return 2; }','int32 k(int32 v) { requires v == 1; ensures result == 1; }','int go(void) { return k(1); }')
c('arr','#define N 1\nstruct s { char a[N]; };\nstatic int k(struct s *p) { return sizeof(p->a); }','#define N 2\nstruct s { char a[N]; };\nstatic int k(struct s *p) { return sizeof(p->a); }','int32 k(struct s* p) { ensures result == 1; }','int go(void) { struct s v; return k(&v); }')
# via a middle import
def m(k,b):
    d=R+k+'_mid'; w(k,'mid',K%1+'\n','verifying "a.c";\nint32 k() { ensures result == 1; }\n',b+'\nint go(void) { return k(); }\n','import "m.click";\nverifying "p.c";\nint32 go() { ensures result == 1; }\n'); open(d+'/m.click','w').write('import "a.click";\n')
m('F',K%2); m('T',K%1)
