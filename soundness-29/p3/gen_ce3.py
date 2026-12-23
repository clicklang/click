s=open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_ce.py').read().split("p('direct'")[0].replace("p3/7712/'","p3/7729b/'"); exec(s)
L='int g() noexcept { return 1; }\n'
def q(n,src,lib,args=(),iface=None):
    p(n,'F','','return 1;'); d=B+'F_'+n
    open(d+'/a.cpp','w').write(src); open(d+'/zlib.cpp','w').write(lib)
    if args:
        j=json.load(open(d+'/click.project.json')); j['units']['a']['args']+=list(args); json.dump(j,open(d+'/click.project.json','w'))
use='int f() noexcept { const int n = g(); return n; }\n'
q('a_weak','constexpr __attribute__((weak)) int g() noexcept { return 2; }\n'+use,L)
q('a_gnuinl','extern inline constexpr __attribute__((gnu_inline)) int g() noexcept { return 2; }\n'+use,L)
q('a_gnuinl2','extern inline constexpr __attribute__((__gnu_inline__)) int h() noexcept { return 2; }\nconstexpr int g() noexcept { return h(); }\n'+use,'int h() noexcept { return 1; }\n')
q('a_weakh','constexpr __attribute__((weak)) int h() noexcept { return 2; }\nconstexpr int g() noexcept { return h(); }\n'+use,'int h() noexcept { return 1; }\n')
q('a_selany','constexpr __attribute__((selectany)) int g() noexcept { return 2; }\n'+use,L)
q('a_asm','constexpr int g() noexcept __asm__("gg");\nconstexpr int g() noexcept { return 2; }\n'+use,'extern "C" __attribute__((weak)) int gg() noexcept { return 1; }\n')
q('a_wvar','extern const int k;\nconstexpr __attribute__((weak)) int k = 2;\nconstexpr int g() noexcept { return k; }\n'+use,'extern const int k = 1;\n')
q('a_wvari','inline constexpr __attribute__((weak)) int k = 2;\nconstexpr int g() noexcept { return k; }\n'+use,'extern const int k = 1;\n')
q('a_waddr','extern __attribute__((weak)) int w;\nconstexpr int g() noexcept { return &w ? 1 : 2; }\n'+use,'int w;\n')
q('a_enif','constexpr int h(int x) noexcept __attribute__((enable_if(__builtin_constant_p(x), ""))) { return 2; }\nconstexpr int h(long x) noexcept { return 1; }\nconstexpr int k(int y) noexcept { return h(y); }\nconstexpr int g() noexcept { return k(3); }\n'+use,'')
q('a_ps','constexpr int k(const char *s __attribute__((pass_object_size(0)))) noexcept { return 1; }\nconstexpr int g() noexcept { return k("a"); }\n'+use,'')
q('a_static','struct T { static constexpr int k = 2; };\nconstexpr int g() noexcept { return T::k; }\n'+use,'')
u2='int f() noexcept { int n = g(); return n; }\n'
q('b_asmh','constexpr int h() noexcept __asm__("hh");\nconstexpr int h() noexcept { return 2; }\nconstexpr int g() noexcept { return h(); }\n'+use,'')
q('b_weakm','struct S { __attribute__((weak)) constexpr int m() const noexcept; };\nconstexpr int S::m() const noexcept { return 2; }\nconstexpr S A{};\nconstexpr int g() noexcept { return A.m(); }\n'+use,'struct S { int m() const noexcept; };\nint S::m() const noexcept { return 1; }\n')
q('b_weakrh','constexpr __attribute__((weak)) int h() noexcept { return 2; }\nconstexpr int g() noexcept { return h(); }\n'+u2,'int h() noexcept { return 1; }\n')
q('b_gnurh','extern inline constexpr __attribute__((__gnu_inline__)) int h() noexcept { return 2; }\nconstexpr int g() noexcept { return h(); }\n'+u2,'int h() noexcept { return 1; }\n')
q('b_prag','constexpr int h() noexcept;\n#pragma weak _Z1hv\nconstexpr int h() noexcept { return 2; }\nconstexpr int g() noexcept { return h(); }\n'+use,'int h() noexcept { return 1; }\n')
q('b_wk','constexpr __attribute__((weak)) int g() noexcept;\n#pragma weak _Z1gv\nconstexpr int g() noexcept { return 2; }\n'+use,L)
