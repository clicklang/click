import os,subprocess
B='/tmp/claude-0/s/559362094638/scratchpad/p3/7644/'; os.makedirs(B,exist_ok=True)
P='''int g(int* p) noexcept { *p = 2; return 5; }
int gr(int& p) noexcept { p = 2; return 5; }
int h(int a, int b) noexcept { return a; }
int h2(int a, int b) noexcept { return b; }
int h3(int a, int b, int c) noexcept { return a; }
int id(int a) noexcept { return a; }
struct S { int k; int m; };
int gs(S& s) noexcept { s.k = 2; return 5; }
int rd(const int& a, int b) noexcept { return a; }
int two(int a, int b) noexcept { return a; }
'''
KP='int32 g(int32* p) { owns p[0..1]; ensures *p == 2; ensures result == 5; }\nint32 gr(int32& p) { owns p; ensures p == 2; ensures result == 5; }\nint32 h(int32 a, int32 b) { ensures result == a; }\nint32 h2(int32 a, int32 b) { ensures result == b; }\nint32 h3(int32 a, int32 b, int32 c) { ensures result == a; }\nint32 id(int32 a) { ensures result == a; }\nint32 gs(S& s) { owns s.k; ensures s.k == 2; ensures result == 5; }\nint32 rd(const int32& a, int32 b) { views a; ensures result == a; }\nint32 two(int32 a, int32 b) { ensures result == a; }\n'
use={'g':'g(','gr':'gr(','h':'h(','h2':'h2(','h3':'h3(','id':'id(','gs':'gs(','rd':'rd(','two':'two('}
def u(n,body,ks,ty='F',sig='int f() noexcept',ks2=None):
    import re
    need=[x for x in use if re.search(r'\b%s\('%x,body)]
    src='\n'.join(l for l in P.split('\n') if l.startswith('struct') or any(re.match(r'int %s\('%x,l) for x in need))
    kk='\n'.join(l for l in KP.split('\n') if any(re.match(r'int32 %s\('%x,l) for x in need))
    for k in ks:
        s='''# t

```cpp filename=s.cpp function=f profile=normal_only
%s
%s { %s }
```

```click
verifying "s.cpp";
%s
int32 f(%s) { ensures result == %d; }
```

```expect
pass
```
'''%(src,sig,body,kk,sig.split('(')[1].split(')')[0].replace('int','int32'),k)
        open(B+'%s_%s_%d.md'%(ty,n,k),'w').write(s)
V=(2,7)
u('base','int l = 7; int r = h(l, g(&l)); return r;',V); u('rev','int l = 7; int r = h2(g(&l), l); return r;',V); u('ref','int l = 7; int r = h(l, gr(l)); return r;',V); u('ref2','int l = 7; int& q = l; int r = h(l, gr(q)); return r;',V); u('ptr','int l = 7; int* q = &l; int r = h(l, g(q)); return r;',V); u('viaref','int l = 7; int& q = l; int r = h(q, gr(l)); return r;',V); u('deref','int l = 7; int* q = &l; int r = h(*q, g(&l)); return r;',V)
u('three','int l = 7; int r = h3(l, 1, g(&l)); return r;',V); u('nest','int l = 7; int r = h(id(l), g(&l)); return r;',V); u('nest2','int l = 7; int r = h(l, id(g(&l))); return r;',V); u('expr','int l = 7; int r = h(l + 0, g(&l)); return r;',V); u('ret','int l = 7; return h(l, g(&l));',V); u('fld','S s; s.k = 7; s.m = 0; int r = h(s.k, gs(s)); return r;',V); u('fldp','S s; s.k = 7; s.m = 0; int r = h(s.k, g(&s.k)); return r;',V)
u('plus','int l = 7; int r = l + g(&l); return r;',(7,12)); u('plus2','int l = 7; int r = g(&l) + l; return r;',(7,12)); u('cmp','int l = 7; if (h(l, g(&l)) == 2) { return 1; } return 0;',(0,1)); u('asg','int l = 7; int r = 0; r = h(l, g(&l)); return r;',V); u('wh','int l = 7; int r = 0; while (r < 1) { r = h(l, g(&l)); } return r;',V); u('stm','int l = 7; int r = 0; int* q = &r; *q = h(l, g(&l)); return r;',V)
u('parm','int r = h(l, g(&l)); return r;',V,sig='int f(int l) noexcept'); u('crd','int l = 7; int r = rd(l, g(&l)); return r;',(7,)); u('late','int l = 7; int m = 1; int* q = &m; int r = 0; int i = 0; while (i < 2) { r = h(l, g(q)); q = &l; i = i + 1; } return r;',V); u('compound','int l = 7; l += g(&l); return l;',(12,)); u('cond','int l = 7; int r = h(l > 5 ? 7 : 2, g(&l)); return r;',V)
def t(n,b,k): u(n,b,(k,),'T')
t('other','int l = 7; int m = 1; int r = h(l, g(&m)); return r;',7); t('tmp','int l = 7; int k = l; int r = h(k, g(&l)); return r;',7); t('seq','int l = 7; int a = g(&l); int r = h(l, a); return r;',2); t('const','int l = 7; int r = h(3, g(&l)); return r;',3); t('noaddr','int l = 7; int r = h(l, id(l)); return r;',7); t('id2','int l = 7; int r = h(id(l), id(3)); return r;',7); t('ref','int l = 7; int m = 1; int r = h(l, gr(m)); return r;',7); t('after','int l = 7; int r = h(l, id(2)); int s = g(&l); return r;',7); t('before','int l = 7; int s = g(&l); int r = h(l, id(2)); return r;',2)
