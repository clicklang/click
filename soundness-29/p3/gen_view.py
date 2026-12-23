import os
B='/tmp/claude-0/s/559362094638/scratchpad/p3/7634'
os.makedirs(B, exist_ok=True); os.chdir(B)
Q='4611686018427387904u64'
def th(n,req,ens,by,sig='p: int32*, n: uint64',pre=''):
    os.makedirs(n, exist_ok=True); open(n+'/p.click','w').write('import click::separation;\n'+pre+'theorem t(%s) { %s ensures %s by { %s close(); } }\n'%(sig,req,ens,by)); open(n+'/e','w').write(req+' => '+ens+' / '+by[:160])
on=lambda hi,k='0u64',lo='0u64',p='p':'apply(click::separation::viewable_offset_nonnull(%s, %s, %s, %s)); '%(p,lo,hi,k)
rs=lambda a,b:'apply(click::separation::viewable_restrict(%s, %s)); '%(a,b)
Z='requires to_integer(n * 4u64) == 0; requires 0u64 < n; '
hv='have viewable(p[0u64..n]) by { close(); } '; hm='have viewable(memory(p[0u64..n])) by { close(); } '
A='memory(p[0u64..n])'; E='memory(p[0u64..1u64])'
th('F_const','','p != 0',on(Q)); th('F_z',Z,'p != 0',on('n')); th('F_hv',Z,'p != 0',hv+on('n')); th('F_hm',Z,'p != 0',hm+on('n'))
th('F_rs',Z,'p != 0',hv+rs(A,E)+on('1u64')); th('F_rsm',Z,'p != 0',hm+rs(A,E)+on('1u64')); th('F_rs2',Z,'viewable(p[0u64..1u64])',hv+rs(A,E)); th('F_rs3',Z,'viewable(p[0u64..1u64])',rs(A,E)); th('F_rs4','','viewable(p[0u64..1u64])',rs('memory(p[0u64..%s])'%Q,E))
th('F_rs5',Z,'viewable(p[0u64..1u64])',hv+'have contains(%s, %s) by { close(); } '%(A,E)+rs(A,E)); th('F_cl',Z,'viewable(p[0u64..1u64])',hv); th('F_cl0',Z,'viewable(p[0u64])',hv); th('F_def',Z,'defined(p[0u64])',hv); th('F_nn',Z,'p != 0',hv)
th('F_rs32',Z,'viewable(p[0..1])',hv+rs(A,'memory(p[0..1])')); th('F_rscell',Z,'viewable(memory(p[0u64]))',hv+rs(A,'memory(p[0u64])'))
th('F_star',Z,'p != 0',hv+'have viewable(p[n..n]) by { close(); } apply(click::separation::viewable_star(%s, memory(p[n..n]))); '%A+rs('star(%s, memory(p[n..n]))'%A,E)+on('1u64')); th('F_star2',Z,'p != 0',hv+'have viewable(q[0u64..0u64]) by { close(); } apply(click::separation::viewable_star(%s, memory(q[0u64..0u64]))); '%A+rs('star(%s, memory(q[0u64..0u64]))'%A,A)+rs(A,E)+on('1u64'),'p: int32*, q: int32*, n: uint64')
th('F_starsplit','requires to_integer(n * 4u64) == 0; requires 1u64 < n; ','p != 0','have viewable(p[0u64..n]) by { close(); } '+rs(A,'star(memory(p[0u64..1u64]), memory(p[1u64..n]))')+rs('star(memory(p[0u64..1u64]), memory(p[1u64..n]))',E)+on('1u64'))
th('F_mid','requires to_integer((n - m) * 4u64) == 0; requires m < n; ','p != 0','have viewable(p[m..n]) by { close(); } '+on('n','m','m'),'p: int32*, m: uint64, n: uint64'); th('F_rev','requires n == 1u64; ','p != 0','have viewable(p[2u64..n]) by { close(); } '+on('n')); th('F_revw','requires to_integer((n - m) * 4u64) == 0; requires n < m; ','p != 0','have viewable(p[m..n]) by { close(); } '+rs('memory(p[m..n])',E)+on('1u64'),'p: int32*, m: uint64, n: uint64')
for k,s in (('imp','(viewable(p[0u64..n])) implies p != 0'),('fa','forall(m: uint64) { viewable(p[0u64..m]) implies (m == 0u64 or p != 0) }')):
    th('F_g'+k,Z,s,'intro(); '+on('n') if k=='imp' else 'intro(m); intro(); '+on('m'))
th('F_ex','requires exists(m: uint64) { 0u64 < m and viewable(p[0u64..m]) }; requires p == 0; ','1 == 2','let w = obtain(exists(m: uint64) { 0u64 < m and viewable(p[0u64..m]) }); '+on('w')) if 0 else None
th('F_exg',Z,'exists(m: uint64) { 0u64 < m and viewable(p[0u64..m]) }','witness(n); '); th('F_exc',Z,'p != 0','have exists(m: uint64) { 0u64 < m and viewable(p[0u64..m]) } by { witness(n); close(); } let w = obtain(exists(m: uint64) { 0u64 < m and viewable(p[0u64..m]) }); '+on('w'))
FN='function v(p: int32*, n: uint64) -> Bool { viewable(p[0u64..n]) }\n'; FM='function v(p: int32*, n: uint64) -> Bool { viewable(memory(p[0u64..n])) }\n'
for k,f in (('',FN),('m',FM)):
    th('F_fn'+k,Z,'p != 0','have v(p, n) by { reveal(v(p, n)); close(); } reveal(v(p, n)); '+on('n'),pre=f); th('F_fna'+k,Z,'p != 0','have v(p, n) by { reveal(v(p, n)); close(); } apply(u(p, n)); ',pre=f+'theorem u(p: int32*, n: uint64) { requires v(p, n); requires 0u64 < n; ensures p != 0 by { reveal(v(p, n)); %s close(); } }\n'%on('n'))
for k,a in (('u','viewable(p[0u64..n])'),('um','viewable(memory(p[0u64..n]))')):
    U='theorem u(p: int32*, n: uint64) { requires %s; requires 0u64 < n; ensures p != 0 by { %s close(); } }\n'%(a,on('n'))
    th('F_lem'+k,Z,'p != 0',hv+hm+'apply(u(p, n)); ',pre=U); th('F_lemc'+k,'','p != 0','apply(u(p, %s)); '%Q,pre=U); th('F_impl'+k,Z,'p != 0','have (%s) implies p != 0 by { intro(); apply(u(p, n)); close(); } '%a+hv+hm,pre=U)
th('F_b32','requires n == 1073741824; ','p != 0','have viewable(p[0..n]) by { close(); } apply(click::separation::viewable_offset_nonnull(p, 0u64, 1u64, 0u64)); ','p: int32*, n: int32'); th('F_w8','requires n == 2305843009213693952u64; ','p != 0','have viewable(p[0u64..n]) by { close(); } '+rs(A,E)+on('1u64'),'p: int64*, n: uint64')
th('F_same',Z,'p != 0','have viewable(p[0u64..0u64]) by { close(); } have viewable(p[0u64..n]) by { close(); } '+rs(A,E)+on('1u64')); th('F_genT',Z,'p != 0','apply(u(p, n)); ',pre='theorem u<T>(p: T*, n: uint64) { requires viewable(p[0u64..n]); requires 0u64 < n; ensures p != 0 by { %s close(); } }\n'%on('n'))
# C + resource facts
def cf(n,c,k): os.makedirs(n, exist_ok=True); open(n+'/p.c','w').write(c+'\n'); open(n+'/p.click','w').write('import click::separation;\nverifying "p.c";\n'+k+'\n'); open(n+'/e','w').write(k[:220])
C='int f(int *p) { if (p == 0) return 1; return 0; }\nint z(void) { return f(0); }'
for k,a in (('v','viewable(p[0u64..n])'),('m','viewable(memory(p[0u64..n]))')):
    R='resource r(p: int32*, n: uint64) { fact %s; fact 0u64 < n; }\n'%a
    cf('F_res'+k,C,R+'int32 f(int32* p) { ensures result == 0; } by { fold(r(p, %s)); unfold(r(p, %s)); %s step_until(function.exit); close(); }\nint32 z() { ensures result == 0; }'%(Q,Q,on(Q)))
    cf('F_resrs'+k,C,R+'int32 f(int32* p) { ensures result == 0; } by { fold(r(p, %s)); unfold(r(p, %s)); %s step_until(function.exit); close(); }\nint32 z() { ensures result == 0; }'%(Q,Q,rs('memory(p[0u64..%s])'%Q,E)+on('1u64')))
    cf('F_resc'+k,'int f(int *p, unsigned long n) { if (p == 0) return 1; return 0; }\nint z(void) { return f(0, 4611686018427387904UL); }',R+'int32 f(int32* p, uint64 n) { owns r(p, n); ensures result == 0; } by { observe(r(p, n)); %s step_until(function.exit); close(); }\nint32 z() { ensures result == 0; } by { fold(r(0, %s)); step(); step(); close(); }'%(on('n'),Q))
    cf('F_req'+k,'int f(int *p, unsigned long n) { if (p == 0) return 1; return 0; }\nint z(void) { return f(0, 4611686018427387904UL); }','int32 f(int32* p, uint64 n) { requires %s; requires 0u64 < n; ensures result == 0; } by { %s step_until(function.exit); close(); }\nint32 z() { ensures result == 0; }'%(a,on('n')))
    cf('F_ens'+k,C,'int32 f(int32* p) { ensures %s; ensures result == 0; } by { %s step_until(function.exit); close(); }\nint32 z() { ensures result == 0; }'%(a.replace('n]',Q+']'),on(Q)))
    cf('F_inv'+k,'int f(int *p, unsigned long n) { int i = 0; while (i < 1) { i = i + 1; } if (p == 0) return 1; return 0; }','int32 f(int32* p, uint64 n) { %s ensures result == 0; } by { step(); step(); loop { invariant 0 <= i and i <= 1; invariant %s; decreases 1 - i; } %s step_until(function.exit); close(); }'%(Z,a,on('n')))
# true
th('T_basic','requires viewable(p[0u64..n]); requires 0u64 < n; ','p != 0',on('n')); th('T_mem','requires viewable(memory(p[0u64..n])); requires 0u64 < n; ','p != 0',on('n')); th('T_rs','requires viewable(p[0u64..n]); requires 1u64 <= n; ','viewable(p[0u64..1u64])',rs(A,E)); th('T_rsm','requires viewable(memory(p[0u64..n])); requires 1u64 <= n; ','viewable(p[0u64..1u64])',rs(A,E))
th('T_c','requires viewable(p[0u64..4u64]); ','p != 0',on('4u64')); th('T_32','requires viewable(p[0..n]); requires 1 <= n; ','viewable(p[0..1])',rs('memory(p[0..n])','memory(p[0..1])'),'p: int32*, n: int32'); th('T_32m','requires viewable(memory(p[0..n])); requires 1 <= n; ','viewable(p[0..1])',rs('memory(p[0..n])','memory(p[0..1])'),'p: int32*, n: int32')
th('T_u8','requires viewable(p[0u64..n]); requires 0u64 < n; ','p != 0',on('n'),'p: uint8*, n: uint64'); th('T_star','requires viewable(p[0u64..n]); requires viewable(q[0u64..n]); ','viewable(star(memory(p[0u64..n]), memory(q[0u64..n])))','apply(click::separation::viewable_star(memory(p[0u64..n]), memory(q[0u64..n]))); ','p: int32*, q: int32*, n: uint64')
th('T_lem','requires viewable(p[0u64..n]); requires 0u64 < n; ','p != 0','apply(u(p, n)); ',pre='theorem u(p: int32*, n: uint64) { requires viewable(memory(p[0u64..n])); requires 0u64 < n; ensures p != 0 by { %s close(); } }\n'%on('n')); th('T_bnd','requires viewable(p[0u64..n]); ','n <= 2305843009213693951u64','')
cf('T_view','int f(int *p, unsigned long n) { return 0; }','int32 f(int32* p, uint64 n) { views p[0u64..n]; requires 0u64 < n; ensures p != 0; } by { %s step_until(function.exit); close(); }'%on('n')); cf('T_res','int f(int *p, unsigned long n) { return 0; }','resource r(p: int32*, n: uint64) { owns p[0u64..n]; fact viewable(p[0u64..n]); }\nint32 f(int32* p, uint64 n) { owns r(p, n); ensures result == 0; } by { unfold(r(p, n)); fold(r(p, n)); step(); close(); }')
# more routes for #7631
def r31(n,c,k): cf('../7631r/'+n,c,k)
os.makedirs('../7631r', exist_ok=True)
M='2305843009213693951u64'; W='18446744073709551615u64'
for v in ('owns','views'):
    R='resource none(p: int32*, a: uint64) { %s p[a..a]; }\n'%v
    r31('F_make_'+v,'void make(int *p, unsigned long a) {}\nvoid use(int *p, unsigned long a) {}\nint run(int *p) { make(p, 18446744073709551615UL); use(p, 18446744073709551615UL); return 1; }',R+'void make(int32* p, uint64 a) { produces none(p, a); } by { fold(none(p, a)); step_until(function.exit); close(); }\nvoid use(int32* p, uint64 a) { consumes none(p, a); ensures a <= %s; } by { unfold(none(p, a)); step_until(function.exit); close(); }\nint32 run(int32* p) { ensures result == 2; }'%M)
    r31('F_fold_'+v,'int f(int *p, unsigned long a) { return 1; }',R+'int32 f(int32* p, uint64 a) { ensures a <= %s; } by { fold(none(p, a)); unfold(none(p, a)); step_until(function.exit); close(); }'%M)
    r31('F_twost_'+v,'int f(int *p, unsigned long a) { return 1; }',R.replace('p[a..a]','p[a..a + 0u64]')+'int32 f(int32* p, uint64 a) { ensures a <= %s; } by { fold(none(p, a)); unfold(none(p, a)); step_until(function.exit); close(); }'%M)
    r31('F_two_'+v,'int f(int *p, unsigned long a, unsigned long b) { return 1; }','resource none(p: int32*, a: uint64, b: uint64) { %s p[a..b]; fact a == b; }\n'%v+'int32 f(int32* p, uint64 a, uint64 b) { requires a == b; ensures a <= %s; } by { fold(none(p, a, b)); unfold(none(p, a, b)); step_until(function.exit); close(); }'%M)
    r31('T_fold_'+v,'int f(int *p, unsigned long a) { return 1; }',R+'int32 f(int32* p, uint64 a) { requires a <= 7u64; ensures result == 1; } by { fold(none(p, a)); unfold(none(p, a)); step_until(function.exit); close(); }')
    r31('T_tail_'+v,'int f(int *p, unsigned long a) { return 1; }',R+'int32 f(int32* p, uint64 a) { %s p[0u64..a]; ensures result == 1; } by { fold(none(p, a)); unfold(none(p, a)); step_until(function.exit); close(); }'%v)
    r31('F_br_'+v,'int f(int *p, unsigned long a, int c) { int d; if (c > 0) { d = 1; } else { d = 2; } return 1; }','int32 f(int32* p, uint64 a, int32 c) { ensures a <= %s; } by { step(); branch ensuring { %s p[a..a]; } { true => { step(); } false => { step(); } } step_until(function.exit); close(); }'%(M,v))
    r31('F_br32_'+v,'int f(int *p, int a, int b, int c) { int d; if (c > 0) { d = 1; } else { d = 2; } return 1; }','int32 f(int32* p, int32 a, int32 b, int32 c) { %s p[0..4]; requires 0 <= a and a <= 4 and 0 <= b and b <= 4; ensures a <= b; } by { step(); branch ensuring { %s p[a..b]; } { true => { step(); } false => { step(); } } step_until(function.exit); close(); }'%(v,v))
