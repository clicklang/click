import json,os
exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
B='/tmp/claude-0/s/559362094638/scratchpad/p3/7721r/'
P='(d: &mut i32, s: &i32, n: usize) -> usize'; F='pub fn f(y: &[i32; 100]) -> i32 { let x = *y; x[3] }\n'
def r(k,n,src,nm='memcpy',extra={}):
    d=B+k+'_'+n; os.makedirs(d,exist_ok=True); open(d+'/lib.rs','w').write(src+'\n'+F)
    for a,b in extra.items(): open(d+'/'+a,'w').write(b)
    open(d+'/p.click','w').write('verifying "lib.rs";\nfn u::%s(d: &mut i32, s: &i32, n: usize) -> usize { ensures result == n; }\nfn u::f(y: &[i32; 100]) -> i32 { views y[0..100]; ensures result == y[3]; }\n'%nm)
    json.dump({"units":{"u":{"language":"rust","sources":{"lib.rs":{}},"crate":{"name":"u","edition":"2024","features":[],"roots":["u::f","u::"+nm],"files":["lib.rs"]+list(extra)}}}},open(d+'/click.project.json','w'))
b='{ let _ = (d, s); n }'
r('F','base','#[unsafe(no_mangle)]\npub fn memcpy%s %s'%(P,b)); r('F','inner','pub fn memcpy%s { #![unsafe(no_mangle)] let _ = (d, s); n }'%P); r('F','innerx','pub fn own%s { #![unsafe(export_name = "memcpy")] let _ = (d, s); n }'%P,'own'); r('F','conc','#[unsafe(export_name = concat!("mem", "cpy"))]\npub fn own%s %s'%(P,b),'own'); r('F','one','#[unsafe(export_name = "\\x01memcpy")]\npub fn own%s %s'%(P,b),'own'); r('F','raw','#[unsafe(export_name = r"memcpy")]\npub fn own%s %s'%(P,b),'own'); r('F','incs','#[unsafe(export_name = include_str!("n.txt"))]\npub fn own%s %s'%(P,b),'own',{'n.txt':'memcpy'}); r('T','plain','pub fn memcpy%s %s'%(P,b)); r('T','own','#[unsafe(no_mangle)]\npub fn owncpy%s %s'%(P,b),'owncpy')
C='struct big { int a[600]; };\n'; CP='#include <stdint.h>\n'
def c(n,defs,body,bad,sp,con='',sig='void',cs='',k='F'):
    cfd('7721c',k+'_'+n,defs+'\nint f(%s) { %s }\n'%(sig,body),sp+'int32 f(%s) { %s ensures result == %s; }\n'%(cs,con,bad))
for nm in ('memcpy','memmove','memset','memcmp','bcmp','mempcpy'):
    c('cp_'+nm,C+'int %s(int a, int b) { return a; }'%nm,'struct big x; struct big y; x.a[3] = 7; y = x; return y.a[3];',7,'int32 %s(int32 a, int32 b) { ensures result == a; }\n'%nm)
    c('cpp_'+nm,C+'int %s(int *p) { return 1; }'%nm,'struct big x; struct big y; x.a[3] = 7; y = x; return y.a[3];',7,'int32 %s(int32* p) { ensures result == 1; }\n'%nm)
    c('in_'+nm,C+'int %s(int a, int b) { return a; }'%nm,'struct big x = {{0}}; return x.a[3];',0,'int32 %s(int32 a, int32 b) { ensures result == a; }\n'%nm)
c('gv',C+'int memcpy = 3;','struct big x; struct big y; x.a[3] = 7; y = x; return y.a[3];',7,''); c('gva',C+'int memcpy[4];','struct big x; struct big y; x.a[3] = 7; y = x; return y.a[3];',7,'')
for w,ty in (('popcount','unsigned'),('popcountl','unsigned long'),('popcountll','unsigned long long'),('parity','unsigned'),('ffsl','long'),('clz','unsigned'),('ctz','unsigned'),('bswap32','unsigned')):
    for q,qt in (('__popcountdi2','unsigned long'),('__popcountsi2','unsigned'),):
        if 'pop' in w: c(w+q[-3:],'int %s(%s x) { return 5; }'%(q,qt),'return __builtin_%s(3);'%w,2,'int32 %s(%s x) { ensures result == 5; }\n'%(q,{'unsigned long':'uint64','unsigned':'uint32'}[qt]))
c('div128','__int128 __divti3(__int128 a, __int128 b) { return 5; }','__int128 x = 42; __int128 y = 6; return (int)(x / y);',7,'int128 __divti3(int128 a, int128 b) { ensures result == 5; }\n'); c('mul','int __mulodi4(int x) { return 5; }','return 6;',6,'int32 __mulodi4(int32 x) { ensures result == 5; }\n',k='T')
for nm,ty,ck,e,v in (('abs','int','int32','abs(-3)',7),('labs','long','int64','(int)labs(-3)',7),('ffs','int','int32','ffs(4)',7),('isdigit','int','int32','isdigit(65)',7),('toupper','int','int32','toupper(97)',7)):
    for st in ('static ',''): c(('s_' if st else 'x_')+nm,st+'%s %s(%s x) { return 7; }'%(ty,nm,ty),'return %s;'%e,7,'%s %s(%s x) { ensures result == 7; }\n'%(ck,nm,ck))
c('s_sqrt','static double sqrt(double x) { return 7.0; }','return sqrt(4.0) == 7.0;',1,''); c('s_fabs','static double fabs(double x) { return 7.0; }','return fabs(-4.0) == 7.0;',1,''); c('s_labsn','static long labs(long x) { return 7; }','return (int)labs(-3);',7,'')
for w,ty,ct in (('popcount','unsigned','uint32'),('popcountl','unsigned long','uint64'),('parityl','unsigned long','uint64')):
    q='__paritydi2' if 'par' in w else '__popcountdi2'
    c('v'+w,'int %s(unsigned long x) { return 5; }'%q,'return __builtin_%s(x);'%w,1 if 'par' in w else 2,'int32 %s(uint64 x) { ensures result == 5; }\n'%q,sig=ty+' x',cs=ct+' x',con='requires x == 3;')
