import d,g,subprocess,re,sys
from concurrent.futures import ThreadPoolExecutor
C=[]
def c(n,src,own='',extra=''): C.append((n,src,own,extra))
for x in d.C:
    if x[0].startswith('st_') and x[0]!='st_loc': c(x[0],x[1])
K='contract int32 Op(int32 a, int32 b) { ensures 0 == 0; }\n'
c('m_order','int a = 3; int *p = &a; int b = 4; int main(void) { p = &b; *p = a; return a * 10 + b; }')
c('m_cross','int a[2] = {1,2}; int b[2] = {3,4}; int *t[2] = { b, a + 1 }; int main(void) { t[0][1] = 9; return *t[1] * 10 + b[1]; }')
c('m_past','int a[2] = {1,2}; int *e = a + 2; int main(void) { return e[-1]; }')
c('m_past2','int a[2] = {1,2}; int *e = a + 3; int main(void) { return 0; }')
c('m_struct','struct S { char c; int v[2]; short s; }; struct S g[2] = { { 1, { 2, 3 }, 4 }, { 5, { 6, 7 }, 8 } }; int *p = &g[1].v[1]; int main(void) { return *p * 10 + p[-1]; }')
c('m_struct2','struct S { char c; int v[2]; short s; }; struct S g[2] = { { 1, { 2, 3 }, 4 }, { 5, { 6, 7 }, 8 } }; short *p = &g[0].s; int main(void) { *p = 70; return g[0].s + g[1].s; }')
c('m_short','short a[4] = { 1, 2, 3, 70000 }; short *p = a + 3; int main(void) { return *p; }')
c('m_uchar','unsigned char a[4] = { 255, 256, 257, -1 }; int main(void) { return a[0] + a[1] * 1000 + a[2] * 2 + a[3]; }')
c('m_schar','signed char a = 128; signed char *p = &a; int main(void) { return *p; }')
c('m_uint','unsigned a = -1; int main(void) { return a > 0; }')
c('m_long','long a = -1u; long b = -1; int main(void) { return (a > 0) * 10 + (b > 0); }')
c('m_longs','long a = 1u - 2; int main(void) { return a > 0; }')
c('m_ulong','unsigned long a = -1u; int main(void) { return a == -1; }')
c('m_shl','int a = (1 << 4) - 1 >> 1; int b = -8 >> 1; int c = -7 / 2; int e = -7 % 3; int main(void) { return a * 1000 + b * 100 + c * 10 + e; }')
c('m_cast','int a = (unsigned char)300; int b = (signed char)200; int c = (short)65535; int main(void) { return a * 10000 + b * 10 + c; }')
c('m_castcmp','int a = (unsigned char)255 == (signed char)-1; int b = -1 < 1u; int c = -1L < 1u; int main(void) { return a*100 + b*10 + c; }')
c('m_not','int a = ~0u > 0; int b = !5; int c = ~(unsigned char)0; int main(void) { return a*100 + b*10 + c; }')
c('m_cond','long a = 1 ? -1 : 0u; int b = 0 ? 1/1 : 3; int main(void) { return (a > 0) * 10 + b; }')
c('m_and','int a = 0 && 1; int b = 1 || 0; int c = 2 && 3; int main(void) { return a*100 + b*10 + c; }')
c('m_oct','int a = 010; int b = 0x1F; int main(void) { return a * 100 + b; }')
c('m_suffix','int a = 5 - 6u > 0; int b = 2147483648 > 0; int c = 0x80000000 > 0; int e = -0x80000000 > 0; int main(void) { return a*1000 + b*100 + c*10 + e; }')
c('m_chr',"int a = '\\377'; int b = 'a' - 'A'; int c = '\\0'; int main(void) { return a * 100 + b + c; }")
c('m_chrhex',"int a = '\\x80' < 0; int main(void) { return a; }")
c('m_static2','int g(void) { static int n = 5; return ++n; } int main(void) { return g(); }','','int32 g() { owns g::n; requires g::n < 100; ensures result == old(g::n) + 1; ensures g::n == result; }\n')
c('m_dim','int m[2][3] = { { 1, 2 }, { 4 } }; int *p = &m[1][0]; int main(void) { return *p * 100 + m[0][2] * 10 + p[-2]; }')
c('m_dimpast','int m[2][3] = { { 1, 2, 3 }, { 4, 5, 6 } }; int main(void) { int i = 3; return m[0][i]; }')
c('m_str','char *s = "abc"; char *t = "abc"; int main(void) { return s[1] + (s[3] == 0); }')
c('m_streq','char *s = "abc"; char *t = "abc"; int main(void) { return s == t; }')
c('m_strw','char *s = "abc"; int main(void) { s[0] = 98; return 0; }')
c('m_strnul','char *s = "a\\0b"; int main(void) { return s[2] + s[3]; }')
c('m_strcat','char *s = "a" "b\\x41" "C"; int main(void) { return s[2] * 1000 + s[3]; }')
c('m_strarr','char s[] = "ab"; int main(void) { return sizeof s; }')
c('m_infer','int a[] = { [3] = 1, 2 }; int main(void) { return sizeof a / sizeof a[0] * 10 + a[4]; }')
c('m_const','const int k = 3; int a = 3; int main(void) { int *p = &a; *p = 4; return k * 10 + a; }')
c('m_ptrcmp','int a[4]; int *p = a + 1; int *q = a + 3; int main(void) { return (q > p) * 100 + (int)(q - p) * 10 + (p + 2 == q); }')
c('m_ptrne','int a[2]; int b[2]; int *p = a + 2; int *q = b; int main(void) { return p == q; }')
c('m_tent','int a; int a = 5; int a; int *p = &a; int main(void) { return *p; }')
c('m_enum','enum e { A = 5, B, C = 2, D }; int t[] = { A, B, C, D }; int main(void) { return t[0]*1000 + t[1]*100 + t[2]*10 + t[3]; }')
c('m_null','int *p; int *q = 0; int main(void) { return (p == q) * 10 + (p == 0); }')
c('m_boolinit','_Bool a = 2; _Bool b = 0; int main(void) { return a * 10 + b; }')
c('m_bf','struct B { unsigned a : 3; int b : 3; unsigned c : 5; }; struct B g = { 9, 7, 33 }; int main(void) { return g.a * 100 + g.b * 10 + g.c; }')
c('m_bf2','struct B { unsigned a : 3; int b : 3; }; struct B g = { 7, -4 }; int main(void) { g.a++; g.b--; return g.a * 100 + g.b; }')
c('m_bf3','struct B { unsigned a : 3; int b : 3; }; struct B g = { 7, 3 }; int main(void) { g.a += 3; g.b += 1; return g.a * 100 + g.b; }')
c('m_bf4','struct B { unsigned a : 3; unsigned b : 3; }; struct B g = { 7, 3 }; int main(void) { g.a = -1; g.b <<= 2; return g.a * 100 + g.b; }')
F='int add(int a, int b) { return a + b; } int sub(int a, int b) { return a - b; } '
KF='contract Add(op: int32 (int32, int32)) = add;\n'
c('m_fpf','struct O { int (*op)(int, int); int k; }; '+F+'const struct O o = { sub, 1 }; int main(void) { return o.op(9, 4); }','','int32 add(int32 a, int32 b) { requires a < 100; requires b < 100; requires 0 <= a; requires 0 <= b; ensures result == a + b; }\nint32 sub(int32 a, int32 b) { requires a < 100; requires b < 100; requires 0 <= a; requires 0 <= b; ensures result == a - b; }\n')
# union members through structs
UN='union U { int n; unsigned char b[4]; }; struct T { int tag; union U u; }; '
c('m_u1',UN+'int main(void) { struct T t; t.u.n = 0x01020304; return t.u.b[0]; }')
c('m_u2',UN+'int main(void) { struct T t; t.u.n = 0; t.u.b[1] = 1; return t.u.n; }')
c('m_u3',UN+'int main(void) { struct T t; int *p = &t.u.n; *p = 0x01020304; unsigned char *q = &t.u.b[0]; return q[3]; }')
c('m_u4',UN+'int main(void) { struct T t; t.u.n = -1; unsigned char *q = &t.u.b[0]; q[0] = 0; int *p = &t.u.n; return *p; }')
c('m_u5',UN+'int main(void) { struct T t; t.u.b[0] = 5; int *p = &t.u.n; return *p; }')
W='union W { long l; long long ll; }; struct T { int tag; union W u; }; '
c('m_w1',W+'int main(void) { struct T t; t.u.l = 7; long long *q = &t.u.ll; *q = 8; return t.u.l; }')
c('m_w2',W+'int main(void) { struct T t; long *p = &t.u.l; long long *q = &t.u.ll; *p = 1; *q = 2; return *p; }')
c('m_w3',W+'int main(void) { struct T t; struct T s; t.tag = 0; t.u.l = 1; s = t; t.u.ll = 2; return s.u.ll * 10 + t.u.l; }')
def one(x):
    n,src,own,extra=x; o=[]; nat=re.sub(r'\bint f\(void\)','int main(void)',src); src=nat
    for cc,op in (('clang','-O0'),('gcc','-O2')):
        b=f'{g.S}/p16/n/{n}{cc}e'; open(b+'.c','w').write('#include <stdio.h>\n#define main f\n'+src+'\n#undef main\nint main(void) { printf("%d", f()); return 0; }\n')
        p=subprocess.run([cc,'-w',op,*(['-fsanitize=undefined','-fsanitize-trap=undefined'] if cc=='clang' else []),b+'.c','-o',b],capture_output=True,text=True)
        if p.returncode: return n,'CC',p.stderr[:200]
        p=subprocess.run([b],capture_output=True,text=True); o.append('UB' if p.returncode else p.stdout)
    sp=lambda e: extra+f'int32 main() {{ ensures {e}; }}\n'
    if o[0]=='UB': r=g.click('e_'+n+'_u',src+'\n',sp('0 == 0')); return n,'UB-'+r[0],r[1][:200]
    v=int(o[0]); a=g.click('e_'+n+'_t',src+'\n',sp(f'result == {g.cl(v,"int")}')); b=g.click('e_'+n+'_f',src+'\n',sp(f'result == {g.cl(v+1,"int")}')); z=g.click('e_'+n+'_n',src+'\n',sp('0 == 0'))
    return n,f'T-{a[0]} F-{b[0]} N-{z[0]} v={v}'+(' DIFF' if o[0]!=o[1] else ''),(a[1][:260] if a[0]!='ok' else '')
with ThreadPoolExecutor(3) as ex:
    for r in ex.map(one,[x for x in C if re.search(sys.argv[1] if len(sys.argv)>1 else '',x[0])]): print(*r,sep='\t',flush=True)
