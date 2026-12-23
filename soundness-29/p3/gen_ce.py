import os,json
B='/tmp/claude-0/s/559362094638/scratchpad/p3/7712/'
OB='if (__builtin_is_constant_evaluated()) return 2; return 1;'
H='constexpr int h() noexcept { %s }\n'%OB
def p(n,k,pre,body=None,q='const',use=None,sysh=None):
    d=B+k+'_'+n; os.makedirs(d,exist_ok=True)
    src=pre+('constexpr int g() noexcept { %s }\n'%body if body else '')+(use or 'int f() noexcept { %s int n = g(); return n; }\n'%q)
    a=["-ffreestanding","-nostdinc","-nostdinc++"]
    if sysh: os.makedirs(d+'/sys',exist_ok=True); open(d+'/sys/h.h','w').write('#pragma once\n'+sysh); a+=["-isystem","sys"]; src='#include <h.h>\n'+src
    open(d+'/a.cpp','w').write(src)
    open(d+'/g.interface.click','w').write('int32 g() { ensures result == 1; }\n')
    open(d+'/p.click','w').write('import "g.interface.click";\nverifying "a.cpp";\nint32 f() { ensures result == 1; }\n')
    json.dump({"units":{"a":{"language":"c++","args":a,"sources":{"a.cpp":{"functions":["f"]}}}}},open(d+'/click.project.json','w'))
p('direct','F','',OB); p('helper','F',H,'return h();'); p('rt','T','',OB,q=''); p('none','T','','return 1;')
p('virt','F','struct S { constexpr virtual int m() const noexcept = 0; };\nstruct D : S { constexpr int m() const noexcept override { %s } };\n'%OB,'D d; const S &b = d; return b.m();')
p('virt2','F','struct S { constexpr virtual int m() const noexcept { return 1; } };\nstruct D : S { constexpr int m() const noexcept override { %s } };\n'%OB,'D d; const S &b = d; return b.m();')
p('virtglob','F','struct S { constexpr virtual int m() const noexcept = 0; };\nstruct D : S { constexpr int m() const noexcept override { %s } };\nconstexpr D d;\nconstexpr const S *tab = &d;\n'%OB,'return tab->m();')
p('fp','F',H+'constexpr int (*fp)() noexcept = &h;\n','return fp();')
p('fptab','F',H+'constexpr int (*tab[1])() noexcept = {&h};\n','return tab[0]();')
p('fpstat','F',H+'struct T { static constexpr int (*fp)() noexcept = &h; };\n','return T::fp();')
p('fploc','F',H,'int (*fp)() noexcept = &h; return fp();')
p('memfp','F','struct T { constexpr int m() const noexcept { %s } };\nconstexpr int (T::*mp)() const noexcept = &T::m;\n'%OB,'T t; return (t.*mp)();')
p('nttp','F',H+'template <int (*F)() noexcept> constexpr int call() noexcept { return F(); }\n','return call<&h>();')
p('lamvar','F','constexpr auto lam = []() noexcept { %s };\n'%OB,'return lam();')
p('lam','F','','auto l = []() noexcept { %s }; return l();'%OB)
p('dele','F','struct D { int *r; constexpr D(int *p) noexcept : r(p) {} constexpr ~D() { if (__builtin_is_constant_evaluated()) *r = 2; } };\n','int r = 1; D *d = new D(&r); delete d; return r;')
p('deltor','F','struct D { int *r; constexpr D(int *p) noexcept : r(p) {} constexpr ~D() { if (__builtin_is_constant_evaluated()) *r = 2; } };\n','int r = 1; { D d(&r); } return r;')
p('inh','F','struct A { int v; constexpr A(int) noexcept : v(1) { if (__builtin_is_constant_evaluated()) v = 2; } };\nstruct C : A { using A::A; };\n','C b(1); return b.v;')
p('copy','F','struct M { int v = 1; constexpr M() noexcept {} constexpr M(const M &) noexcept { if (__builtin_is_constant_evaluated()) v = 2; } };\nstruct S { M m; };\n','S a; S b = a; return b.m.v;')
p('eqdef','F','struct M { int v = 1; constexpr bool operator==(const M &) const noexcept { return __builtin_is_constant_evaluated(); } };\nstruct S { M m; bool operator==(const S &) const = default; };\n','S a; S b; return a == b ? 2 : 1;')
p('cp','F','constexpr int k(int x) noexcept { return __builtin_constant_p(x) ? 2 : 1; }\n','volatile int z = 0; return 1;') if 0 else p('cp','F','','int x = 0; for (int i = 0; i < 3; ++i) x += i; return __builtin_constant_p(x) ? 2 : 1;')
p('defmem','F',H+'struct S { int v = h(); };\n','S s; return s.v;'); p('defagg','F',H+'struct S { int v = h(); };\n','S s{}; return s.v;'); p('defarg','F',H+'constexpr int k(int x = h()) noexcept { return x; }\n','return k();')
p('conv','F','struct S { constexpr operator int() const noexcept { %s } };\n'%OB,'S s; return s;')
p('sysh','F','','return ice() ? 2 : 1;',sysh='constexpr bool ice() noexcept { return __builtin_is_constant_evaluated(); }\n'); p('sysg','F','',None,sysh='constexpr int g() noexcept { %s }\n'%OB)
p('nstd','F','namespace std { constexpr bool is_constant_evaluated() noexcept { return __builtin_is_constant_evaluated(); } }\n','return std::is_constant_evaluated() ? 2 : 1;')
p('tmpl','F','template <class T> constexpr T h() noexcept { %s }\n'%OB,'return h<int>();')
# other constant contexts (direct g)
G='constexpr int g() noexcept { %s }\n'%OB
for n,u in dict(constinit='constinit int s = g();\nint f() noexcept { return s; }\n',glob='int s = g();\nint f() noexcept { return s; }\n',sloc='int f() noexcept { static int s = g(); return s; }\n',cref='int f() noexcept { const int &r = g(); return r; }\n',clong='int f() noexcept { const long r = g(); return (int)r; }\n',enm='enum E { K = g() };\nint f() noexcept { return K; }\n',arr='int f() noexcept { int a[g()] = {}; return (int)(sizeof a / 4); }\n',nt='template <int N> int t() noexcept { return N; }\nint f() noexcept { return t<g()>(); }\n',ifc='int f() noexcept { if constexpr (g() == 2) { return 2; } return 1; }\n',cbool='int f() noexcept { const bool b = g() == 2; return b ? 2 : 1; }\n',csum='int f() noexcept { const int n = 0 + g(); return n; }\n',cond='int f() noexcept { const int n = true ? g() : 7; return n; }\n',brace='int f() noexcept { const int n{g()}; return n; }\n',paren='int f() noexcept { const int n(g()); return n; }\n',auto='int f() noexcept { const auto n = g(); return n; }\n',struct='struct P { int v; };\nint f() noexcept { const P q{g()}; return q.v; }\n',carr='int f() noexcept { const int q[1] = {g()}; return q[0]; }\n',ptr='int f() noexcept { const int n = g(); const int *q = &n; return *q; }\n',sw='int f() noexcept { switch (2) { case g(): return 2; default: return 1; } }\n',forc='int f() noexcept { int r = 0; for (const int n = g(); r == 0;) { r = n; } return r; }\n',ifi='int f() noexcept { if (const int n = g(); n == 2) { return 2; } return 1; }\n',cc='int f() noexcept { const int m = g(); const int n = m; return n; }\n',lamcap='int f() noexcept { const int n = g(); auto l = [n]() noexcept { return n; }; return l(); }\n',cenum='enum class E : int {};\nint f() noexcept { const E e = E(g()); return (int)e; }\n',cchar='int f() noexcept { const char n = (char)g(); return n; }\n',defp='int id(int x = g()) noexcept { return x; }\nint f() noexcept { return id(); }\n',cvol='int f() noexcept { const volatile int n = g(); return n; }\n',cdouble='int f() noexcept { const double n = g(); return (int)n; }\n').items(): p('u_'+n,'F',G,None,use=u)
