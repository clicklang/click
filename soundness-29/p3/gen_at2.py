import os,re,subprocess,json
B='/tmp/claude-0/s/559362094638/scratchpad/p3/7644b/'
def c(n,a,k,main,other='',exp=None,flags='-O2',click=''):
    d=B+n; os.makedirs(d,exist_ok=True); os.makedirs(B+'x',exist_ok=True); open(d+'/a.cpp','w').write(a+'\n'); open(d+'/e','w').write(n)
    fns=re.findall(r'^int32\*? (\w+)\(|^void (\w+)\(',click,re.M); fns=[x or y for x,y in fns]
    open(d+'/click.project.json','w').write(json.dumps({"units":{"a":{"language":"c++","args":["-ffreestanding","-nostdinc","-nostdinc++",flags],"sources":{"a.cpp":{"functions":fns,"dependencies":[]}}}}}))
    open(d+'/p.click','w').write('verifying "a.cpp";\n'+click+'\n')
    open(B+'x/m.cpp','w').write(a+'\n#include <cstdio>\n'+main+'\n'); open(B+'x/o.cpp','w').write(other+'\n')
    r=subprocess.run(['/usr/lib/llvm-19/bin/clang++','-std=c++20','-w',flags,'-o',B+'x/x',B+'x/m.cpp',B+'x/o.cpp'],capture_output=True,text=True)
    if r.returncode: print('CLANG',n,r.stderr[:200]); return
    o=subprocess.run(['timeout','5',B+'x/x'],capture_output=True,text=True); print('RUN',n,'rc',o.returncode,o.stdout.strip(),'claimed',exp)
M='int main(){ printf("%d",f()); }'
ST='int st(AV p) noexcept { *p = 3; return *p; }\n'; U='alignas(64) static int buf[32]; int main(){ printf("%d",st(buf+1)); }'; KST='int32 st(int32* p) { owns p[0..1]; ensures result == 3; }'
K='int32 f() { ensures result == 1; }'
import json
N='extern void nr() { ensures true; }\n'
c('F_noret2','void nr() noexcept __attribute__((noreturn));\nint f() noexcept { nr(); return 1; }',0,M,other='void nr() noexcept {}',exp=1,click=N+K); c('F_noretty','typedef void NF() noexcept;\n__attribute__((noreturn)) NF nr;\nint f() noexcept { nr(); return 1; }',0,M,other='void nr() noexcept {}',exp=1,click=N+K); c('F_noretc','_Noreturn void nr() noexcept;\nint f() noexcept { nr(); return 1; }',0,M,other='void nr() noexcept {}',exp=1,click=N+K)
c('F_noretdef','__attribute__((noreturn)) typedef void NF() noexcept;\nNF nr;\nint f() noexcept { nr(); return 1; }',0,M,other='void nr() noexcept {}',exp=1,click=N+K)
c('T_noret','void nr() noexcept;\nint f() noexcept { nr(); return 1; }',0,M,other='void nr() noexcept {}',exp=1,click=N+K)
c('F_push','#pragma clang attribute push (__attribute__((const)), apply_to = function)\nint g(int* p) noexcept;\n#pragma clang attribute pop\nint f() noexcept { int l = 1; int a = g(&l); l = 2; int b = g(&l); return b - a; }',0,M,other='int g(int* p) noexcept { return *p; }',exp=1,click='extern int32 g(int32* p) { views p[0..1]; ensures result == *p; }\n'+K)
c('F_pushweak','#pragma clang attribute push (__attribute__((annotate("x"))), apply_to = function)\nint g(int* p) noexcept __attribute__((pure));\n#pragma clang attribute pop\nint f() noexcept { int l = 1; int a = g(&l); return 1; }',0,M,other='int g(int* p) noexcept { return *p; }',exp=1,click='extern int32 g(int32* p) { views p[0..1]; ensures result == *p; }\n'+K)
c('F_redecl','int g(int* p) noexcept;\nint f() noexcept { int l = 1; int a = g(&l); l = 2; int b = g(&l); return b - a; }\n__attribute__((const)) int g(int* p) noexcept;',0,M,other='int g(int* p) noexcept { return *p; }',exp=1,click='extern int32 g(int32* p) { views p[0..1]; ensures result == *p; }\n'+K)
c('F_block','int f() noexcept { __attribute__((const)) int g(int* p) noexcept; int l = 1; int a = g(&l); l = 2; int b = g(&l); return b - a; }',0,M,other='int g(int* p) noexcept { return *p; }',exp=1,click='extern int32 g(int32* p) { views p[0..1]; ensures result == *p; }\n'+K)
# two sources, everything proved
def two(n,a,b,ck,fa,fb,main=M):
    c(n,a,0,main,other=b,exp=1,click=ck); d=B+n; open(d+'/b.cpp','w').write(b+'\n')
    open(d+'/click.project.json','w').write(json.dumps({"units":{"a":{"language":"c++","args":["-ffreestanding","-nostdinc","-nostdinc++","-O2"],"sources":{"a.cpp":{"functions":fa,"dependencies":[]},"b.cpp":{"functions":fb,"dependencies":[]}}}}}))
    s=open(d+'/p.click').read(); open(d+'/p.click','w').write(s.replace('verifying "a.cpp";','verifying "a.cpp";\nverifying "b.cpp";'))
G2='extern "C" int g() noexcept { return 1; }\nextern "C" int other() noexcept { return 2; }'
KG='int32 g() { ensures result == 1; }\nint32 other() { ensures result == 2; }\n'+K
two('F_redef2','extern "C" int g() noexcept;\n#pragma redefine_extname g other\nextern "C" int g() noexcept;\nint f() noexcept { return g(); }',G2,KG,['f'],['g','other']); two('F_redef3','#pragma redefine_extname g other\nextern "C" int g() noexcept;\nint f() noexcept { return g(); }',G2,KG,['f'],['g','other']); two('T_two','extern "C" int g() noexcept;\nint f() noexcept { return g(); }',G2,KG,['f'],['g','other'])
