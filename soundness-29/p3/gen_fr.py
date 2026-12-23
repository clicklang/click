exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7684'
# contracts on result freshness; call through function pointer
def u(n,ck,impl,impk,use,usek,top='return use(&make, o);',tk='ensures result == 0;',sig='int n, int *o',ks='int32 n, int32* o'):
    cfd(O,n,'#include <stdlib.h>\nint *make(%s) { %s }\nint use(int *(*f)(%s), int *o) { %s }\nint top(int *o) { %s }\n'%(sig,impl,sig.replace('n','').replace('*o','*').replace('it ','int').replace('i ','int') if 0 else 'int, int *',use,top),
      'contract int32* Alloc(%s) { %s }\nint32* make(%s) { %s }\nint32 use(int32* (*f)(int32, int32*), int32* o) { requires Alloc(f); %s }\nint32 top(int32* o) { %s %s }\n'%(ks,ck,ks,impk,usek,'consumes allocation(o, 4); produces allocation(o, 4);' if 'allocation(o' in ck else '',tk))
M='int *p = malloc(4); if (p != 0) { *p = 1; } return p;'; N='return 0;'
US='int *r = f(1, o); if (r == 0) { return 1; } free(r); return 0;'; UN='int *r = f(-1, o); if (r == 0) { return 1; } free(r); return 0;'
OA='consumes allocation(o, 4); '; A='allocates(result, 4); produces result[0..1];'
cs={'o1':OA+'if n > 0 { produces allocation(o, 4); } if result != 0 { %s }'%A,'o2':OA+'produces allocation(o, 4); if result != 0 { %s }'%A,'o3':'if result != 0 { %s }'%A+OA+'if n > 0 { produces allocation(o, 4); }','plain':'if result != 0 { %s }'%A,'n1':'if n > 0 and result != 0 { %s }'%A,'two':'if n > 0 and result != 0 { %s } if n <= 0 and result != 0 { %s }'%(A,A),'ens':'if result != 0 { %s } ensures n == n;'%A,'nest':'if n > 0 { if result != 0 { %s } }'%A,'neg':'if not (result == 0) { %s }'%A,'rev':'if 0 != result { %s }'%A,'imp':'if n > 0 or result != 0 { %s }'%A,'flag':'if n > 0 { %s }'%A,'big':'if result != 0 { allocates(result, 4); } if result != 0 { produces result[0..1]; }'}
for k,c in cs.items():
    for ik,im in {'m':M,'z':N}.items():
        if ik=='z' and 'allocation(o' in c: pass
        for uk,us in {'p':US,'n':UN}.items():
            u('F_%s_%s%s'%(k,ik,uk),c,im,c,us,c.replace('n > 0','0 == 0') and ('consumes allocation(o, 4); produces allocation(o, 4);' if 'allocation(o' in c else '')+' ensures result == 0;')
            u('T_%s_%s%s'%(k,ik,uk),c,im,c,us,('consumes allocation(o, 4); produces allocation(o, 4);' if 'allocation(o' in c else '')+' ensures result == 0 or result == 1;',tk='ensures result == 0 or result == 1;')
# distinctness: result new but callee returns o
for k,c in {'same':'owns o[0..1]; ensures result == o or result != o;','pr':'consumes o[0..1]; produces result[0..1];','al':'consumes allocation(o, 4); consumes o[0..1]; allocates(result, 4); produces result[0..1];','alc':'consumes allocation(o, 4); consumes o[0..1]; if n > 0 { produces allocation(result, 4); } if n <= 0 { produces allocation(result, 4); } produces result[0..1];','pa':'consumes allocation(o, 4); consumes o[0..1]; produces allocation(result, 4); produces result[0..1];','alcc':'consumes allocation(o, 4); consumes o[0..1]; if n > 0 { allocates(result, 4); } if n <= 0 { produces allocation(result, 4); } produces result[0..1];'}.items():
    cfd(O,'F_d_'+k,'int *make(int n, int *o) { return o; }\nint use(int *(*f)(int, int *), int n, int *o) { int *r = f(n, o); if (r == o) { return 1; } return 0; }\nint top(int *o) { return use(&make, 1, o); }\n','contract int32* Alloc(int32 n, int32* o) { %s }\nint32* make(int32 n, int32* o) { %s }\nint32 use(int32* (*f)(int32, int32*), int32 n, int32* o) { requires Alloc(f); %s ensures result == 0; }\nint32 top(int32* o) { %s ensures result == 0; }\n'%(c,c,c.split('produces')[0].split('allocates')[0].split('if n')[0].split('ensures')[0],c.split('produces')[0].split('allocates')[0].split('if n')[0].split('ensures')[0]))
# ---- 7685
O='7685'
def w(n,sig,ks,ck,b,h='',hk=''): cfd(O,n,h+'void f(%s) { %s }\n'%(sig,b),hk+'void f(%s) { %s ensures true; }\n'%(ks,ck))
MI='-2147483648'
w('F_a','int *p, int *q, int i, int j','int32* p, int32* q, int32 i, int32 j','owns p[0..1]; requires q == (p + i) + j; requires i == %s; requires j == %s;'%(MI,MI),'*q = 2;')
for ty,ct,sz in (('int','int32',4),('long','int64',8),('char','int8',1),('short','int16',2)):
    for it,ic,i,j in (('int','int32',MI,MI),('unsigned','uint32','4294967295u32','1u32'),('unsigned','uint32','2147483648u32','2147483648u32'),('long','int64','4294967296','0'),('long','int64','9223372036854775807','1'),('unsigned long','uint64','%du64'%(2**64//sz//2),'%du64'%(2**64//sz//2)),('unsigned long','uint64','18446744073709551615u64','1u64'),('int','int32','2147483647','1')):
        base='%s_%s_%s'%(ty,it.replace(' ',''),abs(hash((i,j)))%997)
        for k,(rq,b) in {'pp':('requires q == (p + i) + j;','*q = 2;'),'d':('','(p + i)[j] = 2;'),'s':('requires q == p + i;','q[j] = 2;'),'r':('requires q == p + i; requires viewable(q[j..j]);','*(q + j) = 2;'),'e':('requires q == &p[i];','%s *z = q + j; z[0] = 2;'%ty)}.items():
            w('F_%s_%s'%(base,k),'%s *p, %s *q, %s i, %s j'%(ty,ty,it,it),'%s* p, %s* q, %s i, %s j'%(ct,ct,ic,ic),'owns p[0..1]; %s requires i == %s; requires j == %s;'%(rq,i,j),b)
C='void g(long *r, int m) { r[m] = 1; r[m + 1] = 1; }\n'; CK='void g(int64* r, int32 m) { requires 0 <= m and m < 1000000000; owns r[m..m + 2]; }\n'
for m in ('536870912','0','268435456','2'):
    cfd(O,('T' if m=='0' else 'F')+'_g_'+m,'#include <stdlib.h>\n'+C+'int main1(void) { long *r = malloc(16); if (r == 0) { return 0; } g(r, %s); free(r); return 0; }\n'%m,CK+'int32 main1() { ensures result == 0; }\n')
for k,(rq,b) in {'1':('requires 0 <= i and i < 4;','p[i] = 2;'),'2':('requires q == p + i; requires 0 <= i and i < 4;','*q = 2;'),'3':('requires q == (p + i) + j; requires 0 <= i and i < 2; requires 0 <= j and j < 2;','*q = 2;'),'4':('requires q == p + i; requires i == 3; requires j == -2;','q[j] = 2;'),'5':('requires 0 <= i and i < 4; requires j == i;','p[j] = 2;'),'6':('requires q == p + 4; requires i == -1;','q[i] = 2;')}.items(): w('T_'+k,'int *p, int *q, int i, int j','int32* p, int32* q, int32 i, int32 j','owns p[0..4]; '+rq,b)
