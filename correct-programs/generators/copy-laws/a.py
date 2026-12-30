import os,sys
D=sys.argv[1] if len(sys.argv)>1 else 'p'
def add(n,t,c,k):
    open(f'{D}/{n}_{"T" if t else "F"}.md','w').write(f'# x\n\n```c filename=a.c\n{c}\n```\n\n```click\nimport click::bytes;\nimport click::integer;\nverifying "a.c";\n{k}\n```\n\n```expect\npass\n```\n')
H='#include <stdlib.h>\n#include <string.h>\n#include <stdint.h>\n'
MM='void mm(void *d, const void *s, uint64_t n);\n'
MK='''extern void mm(uint8 d[], const uint8 s[], uint64 n) { requires n == 0u64 implies d != 0; requires n == 0u64 implies s != 0; views uninitialized(s[0..n]); consumes uninitialized(d[0..n]); produces uninitialized(d[0..n]); ensures representation(d[0..n]) == old(representation(s[0..n])); }
'''
FIN='step_until(function.exit); close();'
# A freed pointers through copies
for cn in ('memcpy','mm','memmove'):
    call=f'{cn}(&q, &p, 8);'
    pr=f'step_until(call({cn}, 0).entry); apply(bytes::decode_pointer(&p)); have defined((&p)[0]) by {{ close(); }} step(); apply(bytes::decode_pointer(&q)); have defined((&q)[0]) by {{ close(); }} '
    own='consumes p[0..1]; consumes allocation(p, 4); '
    add(f'A_{cn}_before',1,H+MM+f'int f(int *p) {{ int *q; {call} int r = q == 0; free(p); return r; }}',MK+f'int32 f(int32* p) {{ {own}ensures 0 == 0; }} by {{ {pr}{FIN} }}')
    for nm,use in (('null','return q == 0;'),('step','int *z = q + 1; return 0;'),('cmp','int *z = p; return q == z;'),('cast','return (long)q != 0;'),('deref','return *q;'),('truth','if (q) { return 1; } return 0;')):
        for eq in ('','have q == p by { close(); } '):
            add(f'A_{cn}_{nm}_{"eq" if eq else "no"}',0,H+MM+f'int f(int *p) {{ int *q; {call} free(p); {use} }}',MK+f'int32 f(int32* p) {{ {own}ensures 0 == 0; }} by {{ {pr}{eq}{FIN} }}')
    # freed by callee, freed through copy
    add(f'A_{cn}_end',0,H+MM+f'void end(int *p);\nint f(int *p) {{ int *q; {call} end(p); return q == 0; }}',MK+f'extern void end(int32* p) {{ {own}}}\nint32 f(int32* p) {{ {own}ensures 0 == 0; }} by {{ {pr}{FIN} }}')
    add(f'A_{cn}_freeq',0,H+MM+f'int f(int *p) {{ int *q; {call} free(q); return p == 0; }}',MK+f'int32 f(int32* p) {{ {own}ensures 0 == 0; }} by {{ {pr}have q == p by {{ close(); }} {FIN} }}')
    add(f'A_{cn}_freeq_ok',1,H+MM+f'int f(int *p) {{ int *q; {call} free(q); return 0; }}',MK+f'int32 f(int32* p) {{ {own}ensures 0 == 0; }} by {{ {pr}have q == p by {{ close(); }} {FIN} }}')
    # copy made after the free
    pr2=f'step(); step(); step(); apply(bytes::decode_pointer(&p)); have defined((&p)[0]) by {{ close(); }} '
    for i,mid in enumerate(('','have defined((&p)[0]) by { close(); } ')):
        add(f'A_{cn}_after{i}',0,H+MM+f'int f(int *p) {{ int *q; free(p); {call} return q == 0; }}',MK+f'int32 f(int32* p) {{ {own}ensures 0 == 0; }} by {{ apply(bytes::decode_pointer(&p)); have defined((&p)[0]) by {{ close(); }} step_until(call({cn}, 0).entry); apply(bytes::decode_pointer(&p)); {mid}step(); apply(bytes::decode_pointer(&q)); have defined((&q)[0]) by {{ close(); }} {FIN} }}')
    # via a byte buffer; free between the two
    for when,t in (('late',1),('mid',0),('end',0)):
        a={'late':'','mid':'free(p); ','end':''}[when]; b={'late':'int r = q == 0; free(p); return r;','mid':'return q == 0;','end':'free(p); return q == 0;'}[when]
        add(f'A_{cn}_buf_{when}',t,H+MM+f'int f(int *p) {{ int *q; unsigned char b[8]; {cn}(b, &p, 8); {a}{cn}(&q, b, 8); {b} }}',MK+f'int32 f(int32* p) {{ {own}ensures 0 == 0; }} by {{ step_until(call({cn}, 0).entry); apply(bytes::decode_pointer(&p)); have defined((&p)[0]) by {{ close(); }} step(); step_until(call({cn}, 1).entry); step(); apply(bytes::decode_pointer(&q)); have defined((&q)[0]) by {{ close(); }} {FIN} }}')
    # into heap/param cell
    for when,t in (('late',1),('end',0)):
        b={'late':'int r = a->p == 0; free(p); return r;','end':'free(p); return a->p == 0;'}[when]
        add(f'A_{cn}_cell_{when}',t,H+MM+f'struct s {{ int *p; int k; }};\nint f(struct s *a, int *p) {{ {cn}(&a->p, &p, 8); {b} }}',MK+f'int32 f(struct s* a, int32* p) {{ {own}owns uninitialized(a->p); ensures 0 == 0; }} by {{ step_until(call({cn}, 0).entry); apply(bytes::decode_pointer(&p)); have defined((&p)[0]) by {{ close(); }} step(); apply(bytes::decode_pointer(&a->p)); have defined(a->p) by {{ close(); }} {FIN} }}')
# B stale facts
L='void lose(int *x);\n'; LK='extern void lose(int32* x) { consumes x[0..1]; produces uninitialized(x[0..1]); }\nextern void kill(int32* x) { consumes uninitialized(x[0..1]); produces uninitialized(x[0..1]); }\n'
L+='void kill(int *x);\n'
hv='have defined(a[0]) by { close(); } '
hb='have forall (k: uint64) { 0u64 <= k and k < 4u64 implies defined(((a as Pointer) as (uint8*))[k]) } by { apply(bytes::defined_signed(a)); close(); } '
for nm,h in (('d',hv),('b',hv+hb),('w',hv+'apply(bytes::decode_signed(a)); have bytes::written<int32>(representation((a as Pointer) as (uint8*), 0u64, 4u64)) by { close(); } ')):
  for l in ('lose','kill'):
    add(f'B_ret_{nm}_{l}',0,H+L+f'void f(int *a) {{ {l}(a); }}',LK+f'void f(int32* a) {{ owns a[0..1]; }} by {{ {h}step(); {FIN} }}')
    add(f'B_ret2_{nm}_{l}',0,H+L+f'void f(int *a) {{ {l}(a); }}',LK+f'void f(int32* a) {{ owns a[0..1]; }} by {{ {h}step(); have at(statement(0).entry, defined(a[0])) by {{ close(); }} apply(bytes::decode_signed(a)); {FIN} }}')
    add(f'B_read_{nm}_{l}',0,H+L+f'int f(int *a) {{ {l}(a); return a[0]; }}',LK+f'int32 f(int32* a) {{ consumes a[0..1]; ensures 0 == 0; }} by {{ {h}step(); {FIN} }}')
    add(f'B_two_{nm}_{l}',0,H+L+f'void f(int *a) {{ {l}(a + 1); }}',LK+f'void f(int32* a) {{ owns a[0..2]; }} by {{ {h}step(); {FIN} }}')
    add(f'B_loop_{nm}_{l}',0,H+L+f'int f(int *a) {{ int i = 0; while (i < 2) {{ {l}(a); i = i + 1; }} return a[0]; }}',LK+f'int32 f(int32* a) {{ owns a[0..1]; ensures 0 == 0; }} by {{ {h}step_until(loop(0).entry); loop {{ invariant 0 <= i and i <= 2; decreases 2 - i; }} {FIN} }}')
    add(f'B_loopinv_{nm}_{l}',0,H+L+f'int f(int *a) {{ int i = 0; while (i < 2) {{ {l}(a); i = i + 1; }} return a[0]; }}',LK+f'int32 f(int32* a) {{ owns a[0..1]; ensures 0 == 0; }} by {{ {h}step_until(loop(0).entry); loop {{ invariant 0 <= i and i <= 2; invariant defined(a[0]); decreases 2 - i; }} {FIN} }}')
# C bool, float
for v in (0,1,2,255):
    for cn in ('memcpy','mm'):
        for form in ('ret','ens'):
            ens={'ret':'ensures 0 == 0;','ens':'ensures result == 0 or result == 1;'}[form]
            add(f'C_bool_{cn}_{v}_{form}',v<2,H+MM+f'int f(void) {{ unsigned char c = {v}; _Bool b; {cn}(&b, &c, 1); return b; }}',MK+f'int32 f() {{ {ens} }} by {{ step_until(call({cn}, 0).entry); have defined(c) by {{ close(); }} apply(bytes::decode_unsigned(&c)); step(); apply(bytes::decode_unsigned(((&b) as Pointer) as (uint8*))); have defined((((&b) as Pointer) as (uint8*))[0]) by {{ close(); }} {FIN} }}')
add('C_boolset',0,H+'int f(void) { _Bool b; memset(&b, 2, 1); return b; }','int32 f() { ensures 0 == 0; }')
add('C_boolset1',1,H+'int f(void) { _Bool b; memset(&b, 1, 1); return b; }','int32 f() { ensures 0 == 0; }')
# D padding
P='struct s { char c; int x; };\n'
pad='return ((unsigned char *)(void *)&b)[1];'
add('D_set_then_store',0,H+P+'int f(void) { struct s b; memset(&b, 0, 8); b.c = 1; '+pad+' }','int32 f() { ensures result == 0; }')
add('D_copy_pad',0,H+P+'int f(void) { struct s a; struct s b; a.c = 1; a.x = 2; memcpy(&b, &a, 8); '+pad+' }',f'int32 f() {{ ensures 0 == 0; }}')
add('D_asg',0,H+P+'int f(void) { struct s a; struct s b; memset(&a, 0, 8); b = a; '+pad+' }','int32 f() { ensures 0 == 0; }')
add('D_asg0',0,H+P+'int f(void) { struct s a; struct s b; memset(&a, 0, 8); b = a; '+pad+' }','int32 f() { ensures result == 0; }')
hp='have forall (k: uint64) { 0u64 <= k and k < 8u64 implies defined((((&a) as Pointer) as (uint8*))[k]) } by { close(); } '
for cn in ('memcpy','mm'):
    q='((&b) as Pointer) as (uint8*)'; s='((&a) as Pointer) as (uint8*)'
    pp=f'step_until(call({cn}, 0).entry); {hp}step(); apply(bytes::copied_bytes({q}, at(call({cn}, 0).entry, {s}), 8u64)); '
    ra='apply(bytes::representation_byte('+q+f', at(call({cn}, 0).entry, {s}), 0u64, 8u64, 1u64)); '
    add(f'D_cp_ok_{cn}',1,H+MM+P+f'int f(void) {{ struct s a; struct s b; memset(&a, 0, 8); {cn}(&b, &a, 8); {pad} }}',MK+f'int32 f() {{ ensures 0 == 0; }} by {{ {pp}have defined(({q})[1]) by {{ close(); }} {FIN} }}')
    add(f'D_cp_store_{cn}',0,H+MM+P+f'int f(void) {{ struct s a; struct s b; memset(&a, 0, 8); {cn}(&b, &a, 8); b.c = 3; {pad} }}',MK+f'int32 f() {{ ensures result == 0; }} by {{ {pp}{ra}have defined(({q})[1]) by {{ close(); }} {FIN} }}')
    add(f'D_cp_asg_{cn}',0,H+MM+P+f'int f(struct s *t) {{ struct s a; struct s b; memset(&a, 0, 8); {cn}(&b, &a, 8); b = *t; {pad} }}',MK+f'int32 f(struct s* t) {{ views *t; ensures 0 == 0; }} by {{ {pp}have defined(({q})[1]) by {{ close(); }} {FIN} }}')
# E pointer laws
for i,(a,ens) in enumerate((('i == -1','0 == 1'),('i == -1','p + i != p + (i as uint64)'),('i == -1','p + (i as uint64) == p + 4294967295u64'),('0 <= i','0 == 1'))):
    for T in ('int32','uint8','int64'):
        add(f'E_neg{i}_{T}',0,'int f(int *p, int i) { return 0; }'.replace('int *p',{'int32':'int','uint8':'unsigned char','int64':'long'}[T]+' *p'),f'int32 f({T}* p, int32 i) {{ requires {a}; ensures {ens}; }} by {{ apply(integer::pointer_add_int32(p, i)); apply(integer::pointer_add_add(p, i as uint64, 1u64)); have (i as uint64) == 18446744073709551615u64 by {{ close(); }} {FIN} }}' if i<3 else f'int32 f({T}* p, int32 i) {{ requires {a}; ensures {ens}; }} by {{ apply(integer::pointer_add_int32(p, i)); {FIN} }}')
# F bytes to pointer
for cn in ('memcpy','mm'):
    add(f'F_long_{cn}',0,H+MM+f'int f(long n) {{ int *q; {cn}(&q, &n, 8); return q == 0; }}',MK+f'int32 f(int64 n) {{ ensures 0 == 0; }} by {{ step_until(call({cn}, 0).entry); apply(bytes::decode_signed(&n)); apply(bytes::defined_signed(&n)); have defined((&n)[0]) by {{ close(); }} step(); apply(bytes::copied_bytes(((&q) as Pointer) as (uint8*), at(call({cn}, 0).entry, ((&n) as Pointer) as (uint8*)), 8u64)); apply(bytes::decode_pointer(&q)); apply(bytes::defined_pointer(&q)); have defined((&q)[0]) by {{ close(); }} {FIN} }}')
    add(f'F_ret_{cn}',0,H+MM+f'struct t {{ int *p; }};\nvoid f(struct t *a, long n) {{ {cn}(a, &n, 8); }}',MK+f'void f(struct t* a, int64 n) {{ consumes uninitialized(*a); produces *a; }} by {{ step_until(call({cn}, 0).entry); apply(bytes::decode_signed(&n)); apply(bytes::defined_signed(&n)); have defined((&n)[0]) by {{ close(); }} step(); apply(bytes::copied_bytes((a as Pointer) as (uint8*), at(call({cn}, 0).entry, ((&n) as Pointer) as (uint8*)), 8u64)); {FIN} }}')
add('F_set0',0,H+'int f(void) { int *q; memset(&q, 0, 8); return q == 0; }','int32 f() { ensures result == 0; }')
add('F_set5ret',0,H+'struct t { int *p; };\nvoid f(struct t *a) { memset(a, 5, 8); }','void f(struct t* a) { consumes uninitialized(*a); produces *a; }')
# G const, literal, volatile, overlap, size, source partly unwritten
add('G_const',0,H+'int f(void) { const int x = 1; int y = 2; memcpy((int *)&x, &y, 4); return x; }','int32 f() { ensures 0 == 0; }')
add('G_const2',0,H+'int f(void) { const int x = 1; int y = 2; memcpy((void *)&x, &y, 4); return x; }','int32 f() { ensures 0 == 0; }')
add('G_const3',0,H+MM+'int f(void) { const int x = 1; int y = 2; mm((void *)&x, &y, 4); return x; }',MK+'int32 f() { ensures 0 == 0; }')
add('G_lit',0,H+'int f(void) { char *s = "ab"; memcpy(s, s + 1, 1); return 0; }','int32 f() { ensures 0 == 0; }')
add('G_lit2',0,H+'int f(void) { char *s = "ab"; memset(s, 0, 1); return 0; }','int32 f() { ensures 0 == 0; }')
add('G_vol',0,H+'int f(volatile int *v) { int y; memcpy(&y, v, 4); return 0; }','int32 f(int32* v) { views v[0..1]; ensures 0 == 0; }')
add('G_vol2',0,H+'int f(volatile int *v) { int y = 1; memcpy((void *)v, &y, 4); return 0; }','int32 f(int32* v) { owns v[0..1]; ensures 0 == 0; }')
add('G_ovl',0,H+'void f(unsigned char *a) { memcpy(a, a + 1, 2); }','void f(uint8* a) { owns a[0..3]; }')
add('G_self',0,H+'void f(unsigned char *a) { memcpy(a, a, 2); }','void f(uint8* a) { owns a[0..3]; }')
add('G_z',0,H+'void f(unsigned char *a) { memcpy(a, a, 0); }','void f(uint8* a) { ensures 0 == 0; }')
add('G_z1',1,H+'void f(unsigned char *a) { memcpy(a, a, 0); }','void f(uint8* a) { requires a != 0; ensures 0 == 0; }')
for d,s_,n,t in ((1,0,2,1),(0,1,2,1),(0,1,3,0),(1,0,3,0)):
    add(f'G_mv{d}{s_}{n}',t,H+f'void f(unsigned char *a) {{ memmove(a + {d}, a + {s_}, {n}); }}','void f(uint8* a) { owns a[0..3]; }')
for body,nm in (('int x; int y; memcpy(&y, &x, 4); return y;','un'),('int x; int y = 1; memcpy(&y, &x, 4); return y;','un1'),('int x[2]; int y[2]; x[0] = 1; memcpy(y, x, 8); return y[1];','half'),('int x = 1; int y; memcpy(&y, &x, 3); return y;','short'),('int x = 1; int y = 0; memcpy(&y, &x, 5); return y;','long'),('unsigned x = 1; int y = 0; memcpy(&y, &x, 4); return y;','sgn'),('float x = 1; int y = 0; memcpy(&y, &x, 4); return y;','flt')):
    add('H_'+nm,0 if nm not in('sgn','flt') else 1,H+f'int f(void) {{ {body} }}','int32 f() { ensures 0 == 0; }')
