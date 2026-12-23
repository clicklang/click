import os,json
R='/tmp/claude-0/s/559362094638/scratchpad/p3/7672/'
def w(n,files,click,fns,args=("-ffreestanding","-nostdinc","-nostdinc++"),extra=None,deps=None):
    d=R+n; os.makedirs(d,exist_ok=True)
    for k,v in {**files,**(extra or {})}.items():
        os.makedirs(os.path.dirname(d+'/'+k) or d,exist_ok=True); open(d+'/'+k,'w').write(v)
    src={k:{"functions":fns[k],"dependencies":(deps or {}).get(k,[])} for k in files}
    open(d+'/click.project.json','w').write(json.dumps({"units":{"a":{"language":"c++","args":list(args),"sources":src}}})); open(d+'/p.click','w').write(''.join('verifying "%s";\n'%k for k in files)+click)
B={'b.cpp':'extern "C" int g() noexcept;\nextern "C" int g() noexcept { return 1; }\n','c.cpp':'extern "C" int k2() noexcept;\nextern "C" int k2() noexcept { return 2; }\n'}
K='int32 g() { ensures result == 1; }\nint32 k2() { ensures result == 2; }\nint32 f() { ensures result == 1; }\n'
F={'a.cpp':['f'],'b.cpp':['g'],'c.cpp':['k2']}
A='extern "C" int g() noexcept;\nint f() noexcept { return g(); }\n'
def s(n,a,b='',c='',extra=None,k=K,**z): w(n,{'a.cpp':a,'b.cpp':B['b.cpp']+b,'c.cpp':B['c.cpp']+c},k,F,extra=extra,**z)
ASM='asm(".set g, k2");\n'; PR='#pragma redefine_extname g k2\n'
s('T_ok',A); s('F_asm',ASM+A); s('F_prag',PR+A)
s('F_lm3a','# 1 "x.h" 3\n'+ASM+A); s('F_lm3b','# 1 "x.h" 1 3\n'+PR+'# 1 "a.cpp" 2\n'+A); s('F_lm3c','# 1 "x.h" 1 3\n'+ASM+'# 1 "a.cpp" 2\n'+A); s('F_lm3all','# 1 "x.h" 1 3\n'+PR+'extern "C" int g() noexcept;\n# 3 "a.cpp" 2\nint f() noexcept { return g(); }\n')
for nm,t in {'asm':ASM,'prag':PR+'extern "C" int g() noexcept;\n','lab':'extern "C" int g() noexcept asm("k2");\n'}.items(): s('F_sh_'+nm,'#include "h.h"\n'+A,extra={'h.h':'#pragma GCC system_header\n'+t},deps={'a.cpp':['h.h']}); s('F_shc_'+nm,'#include "h.h"\n'+A,extra={'h.h':'#pragma clang system_header\n'+t},deps={'a.cpp':['h.h']}); s('F_inc_'+nm,'#include "h.h"\n'+A,extra={'h.h':t},deps={'a.cpp':['h.h']}); s('F_isys_'+nm,'#include <h.h>\n'+A,extra={'sys/h.h':t},deps={'a.cpp':['sys/h.h']},args=('-ffreestanding','-nostdinc','-nostdinc++','-isystem','sys'))
s('F_fnasm','void d() noexcept;\n'+A+'void d() noexcept { asm(".set g, k2"); }\n'); s('F_fnasm2',A+'__attribute__((used)) static void d() noexcept { asm(".set g, k2"); }\n'); s('F_tmplasm',A+'template<class T> void d() noexcept { asm(".set g, k2"); }\ntemplate void d<int>();\n'); s('F_clsasm',A+'struct D { __attribute__((used)) static void d() noexcept { asm(".set g, k2"); } };\n'); s('F_lamasm',A+'auto d = []() __attribute__((used)) noexcept { asm(".set g, k2"); return 1; };\nint q = d();\n')
s('F_weakp','#pragma weak g = k2\n'+A); s('F_alias','extern "C" int g() noexcept __attribute__((weakref("k2")));\nint f() noexcept { return g(); }\n'.replace('extern "C" int g','static int g')); s('F_blk','int f() noexcept { extern int g() noexcept asm("k2"); return g(); }\n'); s('F_blkp','extern "C" { int g() noexcept; }\nint f() noexcept { return g(); }\n'.replace('g() noexcept; }','g() noexcept asm("k2"); }')); s('F_unsel',A+'extern "C" int z() noexcept asm("k2");\n'); s('F_bdef',A,b='int other() noexcept asm("zz");\n')
s('F_attrpush','#pragma clang attribute push(__attribute__((weak)), apply_to=function)\n'+A+'#pragma clang attribute pop\n'); s('F_prefix','#pragma redefine_extname _Z1fv k2\n'+A); s('F_ns','namespace N { extern "C" int g() noexcept asm("k2"); }\nint f() noexcept { return N::g(); }\n')
s('F_mang',A.replace('return g()','return _Z2k3v()').replace('extern "C" int g()','extern "C" int _Z2k3v()')+'',k=K)
# variables
def v(n,a,kl): w(n,{'a.cpp':a},kl,{'a.cpp':['f']})
v('F_varlab','int x asm("yy") = 0;\nextern int y asm("yy");\nint f() noexcept { x = 1; y = 2; return x; }\n','int32 f() { owns x; owns y; ensures result == 1; }\n'); v('F_varprag','#pragma redefine_extname y x\nextern int y;\nint x = 0;\nint f() noexcept { x = 1; y = 2; return x; }\n','int32 f() { owns x; owns y; ensures result == 1; }\n'); v('T_var','int y = 0;\nint x = 0;\nint f() noexcept { x = 1; y = 2; return x; }\n','int32 f() { owns x; owns y; ensures result == 1; }\n'); v('F_varset','int x = 0;\nextern int y;\nvoid d() noexcept { asm(".globl y\\n.set y, x"); }\nint f() noexcept { x = 1; y = 2; return x; }\n','int32 f() { owns x; owns y; ensures result == 1; }\n')
v('F_constlab','extern const int y asm("yy");\nconst int y = 1;\nint f() noexcept { return y; }\n','int32 f() { ensures result == 2; }\n')
# built-in names
for nm,(d,cl,r,rt) in {'abs':('int abs(int a) noexcept { return 7; }','abs(-3)',7,'int32 abs(int32 a) { ensures result == 7; }'),'ffs':('int ffs(int a) noexcept { return 7; }','ffs(8)',7,'int32 ffs(int32 a) { ensures result == 7; }'),'isdigit':('int isdigit(int a) noexcept { return 7; }','isdigit(53)',7,'int32 isdigit(int32 a) { ensures result == 7; }'),'toascii':('int toascii(int a) noexcept { return 7; }','toascii(53)',7,'int32 toascii(int32 a) { ensures result == 7; }'),'labs':('long labs(long a) noexcept { return 7; }','(int)labs(-3)',7,'int64 labs(int64 a) { ensures result == 7; }')}.items():
    for tag,ar in {'h':(),'f':('-ffreestanding',),'o':('-O2',)}.items():
        dec=d[:d.index('{')]+';'
        w('F_bi_%s_%s'%(nm,tag),{'a.cpp':'extern "C" %s\nint f() noexcept { return %s; }\n'%(dec,cl),'b.cpp':'extern "C" %s\nextern "C" %s\n'%(dec,d)},'%s\nint32 f() { ensures result == %d; }\n'%(rt,r),{'a.cpp':['f'],'b.cpp':[nm]},args=ar)
# naked, constructor, other promises
for nm,at in {'naked':'__attribute__((naked))','pure':'__attribute__((pure))','const':'__attribute__((const))','retnn':'__attribute__((returns_nonnull))','noinl':'__attribute__((noinline))','sect':'__attribute__((section(".text.g")))','vis':'__attribute__((visibility("hidden")))','ctor':'__attribute__((constructor))','cold':'__attribute__((cold))','noesc':'__attribute__((nothrow))','tgt':'__attribute__((target("avx2")))','disc':'__attribute__((nodiscard))','optn':'__attribute__((optnone,noinline))'}.items(): s('F_at_'+nm if nm in('naked',) else 'T_at_'+nm,A,b='extern "C" int g() noexcept %s;\n'%at)
# fp pragmas
def fp(n,pr,body,e,ar=("-ffreestanding","-nostdinc","-nostdinc++","-O2")): w(n,{'a.cpp':pr+body},'int32 f() { ensures result == %d; }\n'%e,{'a.cpp':['f']},args=ar)
fp('F_fenv','#pragma STDC FENV_ROUND FE_UPWARD\n','int f() noexcept { double a = 1.0; double b = 3.0; double c = a / b; return c > 0.33333333333333331 ? 1 : 0; }\n',0); fp('F_fpre','#pragma clang fp reassociate(on)\n','int f() noexcept { double a = 1.0; double b = 1e16; double c = (a + b) - b; return c == 1.0 ? 1 : 0; }\n',0); fp('F_contract','#pragma STDC FP_CONTRACT ON\n','int f() noexcept { double a = 1.0; return a > 0.0 ? 1 : 0; }\n',0); fp('T_fp','','int f() noexcept { double a = 1.0; double b = 1e16; double c = (a + b) - b; return c == 1.0 ? 1 : 0; }\n',0)
