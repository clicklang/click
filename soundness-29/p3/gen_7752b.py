import os
R='/tmp/claude-0/s/559362094638/scratchpad/p3/7752b/'
def w(k,n,ac,acl,bc,bcl):
    d=R+k+'_'+n; os.makedirs(d,exist_ok=True)
    for f,s in (('a.c',ac),('p.c',bc),('a.click',acl),('p.click',bcl)): open(d+'/'+f,'w').write(s)
def c(n,a,b,spec='int32 k() { ensures result == 1; }',go='int go(void) { return k(); }',gs='int32 go() { ensures result == 1; }',pre=''):
    # F: b differs; T: b identical to a
    for k,bb in (('F',b),('T',a)):
        w(k,n,a+'\n','verifying "a.c";\n'+pre+spec+'\n',bb+'\n'+go+'\n','import "a.click";\nverifying "p.c";\n'+gs+'\n')
import subprocess
def x(n,a,acl,b,bcl,files={}):
    k,nn=n.split('_',1); w(k,nn,a,acl,b,bcl)
    for f,s in files.items(): open(R+n+'/'+f,'w').write(s)
VA='verifying "a.c";\n'; IM='import "a.click";\nverifying "p.c";\n'
one='int32 k() { ensures result == 1; }\n'; go1='int32 go() { ensures result == 1; }\n'; GO='int go(void) { return k(); }\n'
H='static inline int k(void) { return 1; }\n'
# true: shared header, various differing surroundings
x('T_hdr','#include "h.h"\nint u(void) { return 3; }\n',VA+one,'#include "h.h"\n'+GO,IM+go1,{'h.h':H})
x('T_hdr2','#include "h.h"\n',VA+one,'static int zz(int q) { return q; }\nstruct w { int a; };\n#include "h.h"\n'+GO,IM+go1,{'h.h':H})
x('T_hdrs','#include "h.h"\n',VA+'int32 k(struct s* p) { owns *p; ensures result == 1; ensures p->a == 1; }\n','#include "h.h"\nint go(void) { struct s v; return k(&v); }\n',IM+go1,{'h.h':'struct s { int a; int b; };\nstatic inline int k(struct s *p) { p->a = 1; return 1; }\n'})
x('T_loc','static int k(void) { int i = 0; i = i + 1; return i; }\n',VA+one,'static int m(void) { int i = 4; return i; }\nstatic int k(void) { int i = 0; i = i + 1; return i; }\n'+GO,IM+go1)
x('T_strn','static int k(void) { const char *s = "ab"; return s[0] == 97; }\n',VA+one,'static const char *m(void) { return "zz"; }\nstatic int k(void) { const char *s = "ab"; return s[0] == 97; }\n'+GO,IM+go1)
x('T_fwd','static int h(void) { return 1; }\nstatic int k(void) { return h(); }\n',VA+one,'static int h(void);\nstatic int k(void);\n'+GO+'static int k(void) { return h(); }\nstatic int h(void) { return 1; }\n',IM+go1)
x('T_only','static int k(void) { return 1; }\n',VA+one,'int k(void);\n'+GO,IM+go1)
x('T_ext','int k(void) { return 1; }\n',VA+one,'int k(void);\n'+GO,IM+go1)
x('T_fmt','static int k(void) { return 1; }\n',VA+one,'static int k(void)\n{\n   /* c */ return 1;\n}\n'+GO,IM+go1)
x('T_unu','static int k(void) { return 1; }\nstatic int other(void) { return 5; }\n',VA+one,'static int k(void) { return 1; }\nstatic int other(void) { return 6; }\n'+GO,IM+go1)
x('T_glb','int cnt;\nstatic int k(void) { return 1; }\n',VA+one,'static int cnt = 4;\nstatic int k(void) { return 1; }\n'+GO,IM+go1)
x('T_malloc','#include <stdlib.h>\nstatic int k(void) { int *p = malloc(4); if (p) free(p); return 1; }\n',VA+one,'#include <stdlib.h>\nstatic int k(void) { int *p = malloc(4); if (p) free(p); return 1; }\n'+GO,IM+go1)
x('T_two','static int k(void) { return 1; }\n',VA+one,'int k2(void);\nstatic int k(void) { return 1; }\nint go(void) { return k() + k2() - 1; }\n','import "a.click";\nimport "b.click";\nverifying "p.c";\n'+go1,{'b.c':'int k2(void) { return 1; }\n','b.click':'verifying "b.c";\nint32 k2() { ensures result == 1; }\n'})
# false
x('F_hif','#define V 1\n#include "h.h"\n',VA+one,'#define V 2\n#include "h.h"\n'+GO,IM+go1,{'h.h':'static inline int k(void) { return V; }\n'})
x('F_hty','typedef unsigned char T;\n#include "h.h"\n',VA+'int32 k(int32 v) { requires v == 256; ensures result == 1; }\n','typedef int T;\n#include "h.h"\nint go(void) { return k(256); }\n',IM+go1,{'h.h':'static inline int k(int v) { T t = v; return t == 0; }\n'})
x('F_only','static int k(void) { return 1; }\n',VA+one,'int k(void);\n'+GO,IM+go1,{'z.c':'int k(void) { return 2; }\n'})
x('F_mid','static int k(void) { return 1; }\n',VA+one,'int k(void);\nint m(void) { return k(); }\nint go(void) { return m(); }\n','import "a.click";\nverifying "p.c", "z.c";\nint32 m() { ensures result == 1; }\n'+go1,{'z.c':'int k(void) { return 2; }\n'})
x('F_ptr','static int h(void) { return 1; }\nstatic int k(void) { return h(); }\n',VA+one,'static int h2(void) { return 2; }\n#define h h2\nstatic int k(void) { return h(); }\n'+GO,IM+go1)
x('F_glbv','static int g = 1;\nstatic int k(void) { return g; }\n',VA+'int32 k() { views g; requires g == 1; ensures result == 1; }\n','static int g = 1;\nstatic int n = 2;\n#define g n\nstatic int k(void) { return g; }\n#undef g\n'+GO,IM+'int32 go() { views g; requires g == 1; ensures result == 1; }\n')
x('F_tent','static int g;\nint gg(void) { return g; }\nstatic int k(void) { g = 1; return 1; }\n',VA+'int32 k() { owns g; ensures g == 1; ensures result == 1; }\n','int g;\nextern int x(void);\nstatic int k(void) { return 1; }\nint go(void) { k(); return g; }\n',IM+'int32 go() { owns g; ensures result == 1; }\n')
x('F_flex','struct s { int a; };\nstatic int k(struct s *p, struct s *q) { return (int)(sizeof *p) == 4; }\n',VA+'int32 k(struct s* p, struct s* q) { ensures result == 1; }\n','struct s { int a; int c; };\nstatic int k(struct s *p, struct s *q) { return (int)(sizeof *p) == 4; }\nint go(void) { return k(0, 0); }\n',IM+go1)
x('F_own','struct s { int a; };\nstatic int k(struct s *p) { p->a = 0; return 1; }\n',VA+'int32 k(struct s* p) { owns *p; ensures result == 1; }\n','struct s { int a; int c; };\nstatic int k(struct s *p) { p->a = 0; return 1; }\nint go(void) { struct s v; v.c = 7; v.a = 1; k(&v); return v.c == 6; }\n',IM+go1)
x('F_fpg','static int h(void) { return 1; }\nstatic int (*const fp)(void) = h;\nstatic int k(void) { return fp(); }\n',VA+one,'static int h(void) { return 2; }\nstatic int (*const fp)(void) = h;\nstatic int k(void) { return fp(); }\n'+GO,IM+go1)
x('F_div','static int h(void) { return 1; }\nstatic int k(int v) { if (v) return h(); return 1; }\n',VA+'int32 k(int32 v) { ensures result == 1; }\n','static int h(void) { return 2; }\nstatic int k(int v) { if (v) return h(); return 1; }\nint go(void) { return k(1); }\n',IM+go1)
x('F_rec','static int o(int n); static int k(int n) { if (n <= 0) return 1; return o(n - 1); }\nstatic int o(int n) { if (n <= 0) return 1; return k(n - 1); }\n',VA+'int32 k(int32 n) { decreases n; ensures result == 1; }\nint32 o(int32 n) { decreases n; ensures result == 1; }\n','static int o(int n); static int k(int n) { if (n <= 0) return 1; return o(n - 1); }\nstatic int o(int n) { if (n <= 0) return 2; return k(n - 1); }\nint go(void) { return k(1); }\n',IM+go1)
x('F_asm','static int k(void) { return 1; }\n',VA+one,'#pragma redefine_extname k q\nint q(void) { return 2; }\nint k(void);\n'+GO,IM+go1)
