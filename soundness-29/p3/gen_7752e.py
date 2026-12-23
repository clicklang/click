import os
R='/tmp/claude-0/s/559362094638/scratchpad/p3/7752e/'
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
S1='struct s { int a; };\n'; S2='struct s { int a; int b; };\n'
def d(n,decl1,decl2,acl,go,bcl,k='F'):
    x('F_'+n,decl1+'int ua(void) { return 0; }\n',VA+acl,decl2+go,IM+bcl)
    x('T_'+n,decl1+'int ua(void) { return 0; }\n',VA+acl,decl1+go,IM+bcl)
G='int go(void) { return sizeof(struct s); }\n'
d('thsz',S1,S2,'theorem t() { ensures sizeof(struct s) == 4 by { close(); } }\n',G,'int32 go() { ensures result == 4; } by { have sizeof(struct s) == 4 by { apply(t()); close(); } step_until(function.exit); close(); }\n')
d('thp',S1,S2,'theorem t(p: struct s*) { ensures address(p + 1) == address(p) + 4u64 by { close(); } }\n','int go(struct s *p) { return 0; }\n','int32 go(struct s* p) { ensures address(p + 1) == address(p) + 4u64; } by { apply(t(p)); step_until(function.exit); close(); }\n')
d('fnsz',S1,S2,'function sz() -> Integer { sizeof(struct s) }\ntheorem t() { ensures sz() == 4 by { reveal(sz()); close(); } }\n','int go(void) { return 0; }\n','int32 go() { ensures sz() == 4; ensures sz() == sizeof(struct s); } by { have sz() == 4 by { apply(t()); close(); } have sz() == sizeof(struct s) by { reveal(sz()); close(); } step_until(function.exit); close(); }\n')
d('nest','struct i { int a; };\nstruct s { struct i x; };\n','struct i { int a; int b; };\nstruct s { struct i x; };\n','theorem t() { ensures sizeof(struct s) == 4 by { close(); } }\n',G,'int32 go() { ensures result == 4; } by { have sizeof(struct s) == 4 by { apply(t()); close(); } step_until(function.exit); close(); }\n')
d('ord','struct s { int a; int b; };\n','struct s { int b; int a; };\n','theorem t(p: struct s*) { ensures address(&p->b) == address(p) + 4u64 by { close(); } }\n','int go(struct s *p) { return 0; }\n','int32 go(struct s* p) { ensures address(&p->b) == address(p) + 4u64; } by { apply(t(p)); step_until(function.exit); close(); }\n')
d('un','union s { int a; };\n','union s { int a; long b; };\n','theorem t(p: union s*) { ensures address(p + 1) == address(p) + 4u64 by { close(); } }\n','int go(union s *p) { return 0; }\n','int32 go(union s* p) { ensures address(p + 1) == address(p) + 4u64; } by { apply(t(p)); step_until(function.exit); close(); }\n')
d('td','typedef struct { int a; } S;\n','typedef struct { int a; int b; } S;\n','theorem t(p: S*) { ensures address(p + 1) == address(p) + 4u64 by { close(); } }\n','int go(S *p) { return 0; }\n','int32 go(S* p) { ensures address(p + 1) == address(p) + 4u64; } by { apply(t(p)); step_until(function.exit); close(); }\n')
d('td2','typedef int S;\n','typedef long S;\n','theorem t(p: S*) { ensures address(p + 1) == address(p) + 4u64 by { close(); } }\n','int go(S *p) { return 0; }\n','int32 go(S* p) { ensures address(p + 1) == address(p) + 4u64; } by { apply(t(p)); step_until(function.exit); close(); }\n')
d('ptd','struct in { int a; };\nstruct s { struct in *q; };\n','struct in { int a; int b; };\nstruct s { struct in *q; };\n','theorem t(p: struct s*) { ensures address(p->q + 1) == address(p->q) + 4u64 by { close(); } }\n','int go(struct s *p) { return 0; }\n','int32 go(struct s* p) { views *p; ensures address(p->q + 1) == address(p->q) + 4u64; } by { apply(t(p)); step_until(function.exit); close(); }\n')
d('res','struct s { int a; int b; };\n','struct s { int a; int b; int c; };\n','resource cell(p: struct s*) { owns *p; }\ntheorem t(p: struct s*) { ensures sizeof(*p) == 8 by { close(); } }\n','int go(struct s *p) { return 0; }\n','int32 go(struct s* p) { owns cell(p); ensures result == 0; }\n')
d('gc','const int N = 1;\n','static const int N = 2;\n','theorem t() { ensures N == 1 by { close(); } }\n','int go(void) { return N; }\n','int32 go() { ensures result == 1; } by { apply(t()); step_until(function.exit); close(); }\n')
# nested through middle module, and opaque: theorem in a file importing a.click
x('F_mid2',S1+'int ua(void) { return 0; }\n',VA+'theorem t() { ensures sizeof(struct s) == 4 by { close(); } }\n',S2+G,'import "m.click";\nverifying "p.c";\nint32 go() { ensures result == 4; } by { have sizeof(struct s) == 4 by { apply(t()); close(); } step_until(function.exit); close(); }\n',{'m.click':'import "a.click";\n'})
x('F_mid3',S1+'int ua(void) { return 0; }\n',VA+'theorem t() { ensures sizeof(struct s) == 4 by { close(); } }\n',S2+G,'import "m.click";\nverifying "p.c";\nint32 go() { ensures result == 4; } by { have sizeof(struct s) == 4 by { apply(t2()); close(); } step_until(function.exit); close(); }\n',{'m.click':'import "a.click";\nverifying "m.c";\ntheorem t2() { ensures sizeof(struct s) == 4 by { apply(t()); close(); } }\n','m.c':S1+'int um(void) { return 0; }\n'})
x('T_unrel',S1+'struct z { int a; };\nint ua(void) { return 0; }\n',VA+'theorem t() { ensures sizeof(struct s) == 4 by { close(); } }\n',S1+'struct z { long b; };\n'+G,IM+'int32 go() { ensures result == 4; } by { have sizeof(struct s) == 4 by { apply(t()); close(); } step_until(function.exit); close(); }\n')
x('T_nouse',S1+'int ua(void) { return 0; }\n',VA+'theorem t(n: Integer) { ensures n == n by { close(); } }\n',S2+'int go(void) { return 0; }\n',IM+'int32 go() { ensures result == 0; }\n')
