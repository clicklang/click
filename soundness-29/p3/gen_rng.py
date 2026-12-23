import os
B='/tmp/claude-0/s/559362094638/scratchpad/p3/7631'
os.makedirs(B, exist_ok=True); os.chdir(B)
M='2305843009213693951u64'; BIG='18446744073709551615UL'
def w(n,c,k):
    os.makedirs(n, exist_ok=True); open(n+'/p.c','w').write(c+'\n'); open(n+'/p.click','w').write('verifying "p.c";\n'+k+'\n'); open(n+'/e','w').write(n)
def call(n,cl,ens='a <= '+M,cs='int *p, unsigned long a',ks='int32* p, uint64 a',arg='0, '+BIG,pre='',kpre='',by='',body=''):
    w(n,pre+'void look(%s) { %s }\nint run(void) { look(%s); return 1; }'%(cs,body,arg),kpre+'void look(%s) { %s ensures %s; } %s\nint32 run() { ensures result == 2; }'%(ks,cl,ens,by))
for v in ('views','owns','consumes'):
    call('F_'+v,'%s p[a..a];'%v)
call('F_consprod','consumes p[a..a]; produces p[a..a];'); call('F_uninit','consumes uninitialized(p[a..a]); produces uninitialized(p[a..a]);')
call('F_uninito','owns uninitialized(p[a..a]);')
call('F_eqab','requires a == b; views p[a..b];',cs='int *p, unsigned long a, unsigned long b',ks='int32* p, uint64 a, uint64 b',arg='0, %s, %s'%(BIG,BIG))
call('F_leab','views p[a..b];',ens='a <= b',cs='int *p, unsigned long a, unsigned long b',ks='int32* p, uint64 a, uint64 b',arg='0, %s, 0'%BIG)
call('F_revo','owns p[a..b];',ens='a <= b',cs='int *p, unsigned long a, unsigned long b',ks='int32* p, uint64 a, uint64 b',arg='0, 5, 0')
call('F_w1','views p[a..a];',ens='a <= 9223372036854775807u64',cs='unsigned char *p, unsigned long a',ks='uint8* p, uint64 a')
call('F_w8','views p[a..a];',ens='a <= 1152921504606846975u64',cs='long *p, unsigned long a',ks='int64* p, uint64 a')
call('F_w8b','views p[a..a];',ens='a <= 1152921504606846975u64',cs='long *p, unsigned long a',ks='int64* p, uint64 a',arg='0, 1152921504606846976UL')
call('F_edge','views p[a..a];',arg='0, 2305843009213693952UL'); call('F_neg','views p[a..a];',ens='0 <= a',cs='int *p, long a',ks='int32* p, int64 a',arg='0, -5L')
call('F_neg2','views p[a..a];',ens='-100 <= a',cs='int *p, long a',ks='int32* p, int64 a',arg='0, -9223372036854775807L'); call('F_neg32','views p[a..a];',ens='0 <= a',cs='int *p, int a',ks='int32* p, int32 a',arg='0, -5')
call('F_nn','views p[a..a];',ens='p != 0',arg='0, 0'); call('F_plus','views p[a + 1u64..a + 1u64];',ens='a <= '+M,arg='0, 18446744073709551614UL'); call('F_wrap','views p[a + 1u64..a + 1u64];',ens='a <= '+M,arg='0, 18446744073709551615UL')
call('F_wrap2','views p[a..a + 1u64];',ens='a <= '+M,arg='0, 18446744073709551615UL'); call('F_wrapo','owns p[a..a + 4u64];',ens='a <= '+M,arg='0, 18446744073709551612UL')
R='resource buf(p: int32*, a: uint64) { %s p[a..a]; }\n'
for v in ('views','owns'):
    w('F_res_%s'%v,'void look(int *p, unsigned long a) { }\nint run(void) { look(0, %s); return 1; }'%BIG,R%v+'void look(int32* p, uint64 a) { owns buf(p, a); ensures a <= %s; } by { unfold(buf(p, a)); fold(buf(p, a)); step(); close(); }\nint32 run() { ensures result == 2; } by { fold(buf(0 as int32*, 18446744073709551615u64)); step(); step(); close(); }'%M)
    w('F_resk_%s'%v,'int f(int *p, unsigned long a) { return 1; }',R%v+'int32 f(int32* p, uint64 a) { ensures a <= %s; } by { fold(buf(p, a)); unfold(buf(p, a)); step(); close(); }'%M)
    w('T_res_%s'%v,'int f(int *p, unsigned long a) { return 1; }',R%v+'int32 f(int32* p, uint64 a) { requires a <= 10u64; ensures result == 1; } by { fold(buf(p, a)); unfold(buf(p, a)); step(); close(); }')
w('F_fp','void look(int *p, unsigned long a) { }\nint via(void (*f)(int *, unsigned long)) { f(0, %s); return 1; }\nint run(void) { return via(look); }'%BIG,'contract void C(int32* p, uint64 a) { views p[a..a]; ensures a <= %s; }\nvoid look(int32* p, uint64 a) { views p[a..a]; ensures a <= %s; }\nint32 via(void (*f)(int32*, uint64)) { requires C(f); ensures result == 2; }\nint32 run() { ensures result == 2; }'%(M,M))
w('F_ret','int *mk(unsigned long a) { return 0; }\nint run(void) { mk(%s); return 1; }'%BIG,'int32* mk(uint64 a) { produces result[a..a]; }\nint32 run() { ensures result == 2; }')
w('F_prod','void mk(int *p, unsigned long a) { }\nint run(void) { mk(0, %s); return 1; }'%BIG,'void mk(int32* p, uint64 a) { produces p[a..a]; }\nint32 run() { ensures result == 2; }')
w('F_prodv','void mk(int *p, unsigned long a) { }\nint f(int *p, unsigned long a) { mk(p, a); return 1; }','void mk(int32* p, uint64 a) { produces p[a..a]; }\nint32 f(int32* p, uint64 a) { ensures a <= %s; }'%M)
w('F_branch','int f(int *p, unsigned long a, int c) { if (c) { c = 1; } else { c = 2; } return 1; }','int32 f(int32* p, uint64 a, int32 c) { ensures a <= %s; } by { branch ensuring { views p[a..a]; } { true => { step(); } false => { step(); } } step(); close(); }'%M)
w('F_member','struct s { int n; int d[4]; };\nvoid look(struct s *s, unsigned long a) { }\nint run(void) { struct s x; x.n = 1; look(&x, %s); return 1; }'%BIG,'void look(struct s* s, uint64 a) { views s->d[a..a]; ensures a <= 4u64; }\nint32 run() { ensures result == 2; }')
w('F_local','void look(int *p, unsigned long a) { }\nint run(void) { int x[2]; x[0] = 1; x[1] = 1; look(x, %s); return 1; }'%BIG,'void look(int32* p, uint64 a) { views p[a..a]; ensures a <= %s; }\nint32 run() { ensures result == 2; }'%M)
w('F_iter','void look(int *p, unsigned long a) { }\nint run(void) { look(0, %s); return 1; }'%BIG,'resource it(p: int32*, a: uint64) { forall (k: uint64) where 0u64 <= k and k < 0u64 { owns p[a..a]; } }\nvoid look(int32* p, uint64 a) { owns it(p, a); ensures a <= %s; }\nint32 run() { ensures result == 2; }'%M)
# loops: view kept across a loop
w('F_loop','int f(int *p, unsigned long a) { int i = 0; while (i < 2) { i = i + 1; } return 1; }','int32 f(int32* p, uint64 a) { ensures a <= %s; } by { step(); step(); loop { views p[a..a]; invariant 0 <= i and i <= 2; decreases 2 - i; } step(); close(); }'%M)
# true programs with empty tails
S='int *p, unsigned long a, unsigned long n'; K='int32* p, uint64 a, uint64 n'
def tr(n,cl,cb,kb,cs=S,ks=K,pre='void look(int *p, unsigned long a) { }\n',kp='void look(int32* p, uint64 a) { views p[a..a]; }\n'): w('T_'+n,pre+'int f(%s) { %s }'%(cs,cb),kp+'int32 f(%s) { %s ensures result == 1; } %s'%(ks,cl,kb))
tr('tail','views p[0u64..n];','look(p, n); return 1;',''); tr('tailo','owns p[0u64..n];','look(p, n); return 1;',''); tr('zero','','look(p, 0); return 1;',''); tr('const','','look(p, 100); return 1;',''); tr('bound','requires a <= 1000u64;','look(p, a); return 1;','')
tr('mid','views p[0u64..n]; requires a <= n;','look(p, a); return 1;',''); tr('mida','views p[a..n];','look(p, a); return 1;',''); tr('midn','views p[a..n];','look(p, n); return 1;','')
SPL='void sp(int *p, unsigned long a, unsigned long b) { }\n'; KSP='void sp(int32* p, uint64 a, uint64 b) { views p[a..b]; }\n'
tr('split','views p[0u64..n]; requires a <= n;','sp(p, a, n); sp(p, 0, a); return 1;','',pre=SPL,kp=KSP); tr('whole','views p[0u64..n];','sp(p, 0, n); sp(p, n, n); return 1;','',pre=SPL,kp=KSP); tr('minmax','','look(p, 2305843009213693951UL); return 1;','')
tr('i32','requires 0 <= a and a <= n; views p[0..n];','look(p, a); return 1;','',cs='int *p, int a, int n',ks='int32* p, int32 a, int32 n',pre='void look(int *p, int a) { }\n',kp='void look(int32* p, int32 a) { views p[a..a]; }\n'); tr('u32','','look(p, a); return 1;','',cs='int *p, unsigned a, unsigned n',ks='int32* p, uint32 a, uint32 n',pre='void look(int *p, unsigned a) { }\n',kp='void look(int32* p, uint32 a) { views p[a..a]; }\n')
tr('rec','views p[0u64..n];','return sum(p, n);','',pre='int sum(int *p, unsigned long n) { if (n == 0) return 1; return sum(p + 1, n - 1); }\n',kp='int32 sum(int32* p, uint64 n) { views p[0u64..n]; decreases n; ensures result == 1; }\n')
tr('cast','views p[0u64..n];','look(p, n); return 1;','',cs='unsigned char *p, unsigned long a, unsigned long n',ks='uint8* p, uint64 a, uint64 n',pre='void look(unsigned char *p, unsigned long a) { }\n',kp='void look(uint8* p, uint64 a) { views p[a..a]; }\n')
tr('eqn','views p[0u64..n]; requires a == n;','look(p, a); return 1;',''); tr('sz','views p[0u64..n]; requires a <= n;','look(p, a); return 1;','',cs='int *p, unsigned long a, unsigned long n')
