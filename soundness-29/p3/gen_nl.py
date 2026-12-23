exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7669'
def sp(n,body,by,ens='ensures n != 3;',pre='',prek='',top=True,x=''):
    cfd(O,n,pre+'int spin(int n) { %s }\nint top(void) { return spin(3); }'%body,prek+'int32 spin(int32 n) { %s %s }%s\n'%(ens,x,' by { %s }'%by if by else '')+'int32 top() { ensures 0 == 1; }')
L='loop { invariant n == 3; }'
sp('F_known','if (n == 3) { while (n == 3) { } } return n;','branch { true => { %s } false => { } }'%L)
sp('F_for','if (n == 3) { for (;;) { n = 3; } } return n;','branch { true => { %s } false => { } }'%L); sp('F_for1','if (n == 3) { while (1) { } } return n;','branch { true => { %s } false => { } }'%L); sp('F_do','if (n == 3) { do { } while (n == 3); } return n;','branch { true => { %s } false => { } }'%L)
sp('F_pif','while (n == 3) { } return n;','if n == 3 { %s } else { %s step(); close(); }'%(L,'loop { invariant n != 3; }')); sp('F_pif2','while (n == 3) { } return n;','if n == 3 { %s } else { step_until(function.exit); close(); }'%L); sp('F_pif3','while (n == 3) { } return n;','if n == 3 { %s } else { loop { decreases 0; invariant n != 3; } step(); close(); }'%L); sp('F_none','while (n == 3) { } return n;',L+' step(); close();')
sp('F_ret','while (n == 3) { if (n != 3) { return n; } } return n;','loop { invariant n == n; } step(); close();'); sp('F_body','if (n == 3) { while (n == 3) { n = 3; } } return n;','branch { true => { loop { invariant n == 3; maintain by { step(); close(); } } } false => { } }')
sp('F_nest','if (n == 3) { int i = 0; while (i < 1) { while (n == 3) { } i = i + 1; } } return n;','branch { true => { step(); step(); loop { decreases 1 - i; invariant 0 <= i and i <= 1; invariant n == 3; maintain by { %s } } } false => { } }'%L)
sp('F_nest0','if (n == 3) { while (n == 3) { int i = 0; while (i < 1) { i = i + 1; } } } return n;','branch { true => { loop { invariant n == 3; maintain by { step(); step(); loop { decreases 1 - i; invariant 0 <= i and i <= 1; } close(); } } } false => { } }')
sp('F_seq','if (n == 3) { int i = 0; while (i < 1) { i = i + 1; } while (n == 3) { } } return n;','branch { true => { step(); step(); loop { decreases 1 - i; invariant 0 <= i and i <= 1; invariant n == 3; } %s } false => { } }'%L)
sp('F_two','if (n == 3) { while (n == 3) { } } else { while (n == 4) { n = 5; } } return n;','branch { true => { %s } false => { loop { decreases 5 - n; invariant n != 3; } } }'%L)
sp('F_sw','switch (n) { case 3: while (n == 3) { } break; default: break; } return n;','step(); %s'%L); sp('F_ens','if (n == 3) { while (n == 3) { } } return n;','branch ensuring { fact n != 3; } { true => { %s } false => { } }'%L)
sp('F_havefalse','if (n == 3) { while (n == 3) { } } return n;','branch { true => { loop { invariant n == 3; } have 0 == 1 by { close(); } close(); } false => { } }')
sp('F_other','if (n == 3) { int i = 0; while (i < 5) { } } return n;','branch { true => { step(); step(); loop { invariant i == 0; } } false => { } }')
# goto, recursion, callees
sp('F_goto','if (n == 3) { again: goto again; } return n;','branch { true => { step(); } false => { } }'); sp('F_gotoa','if (n == 3) { again: goto again; } return n;',''); sp('F_gotol','if (n == 3) { again: if (n == 3) goto again; } return n;','branch { true => { %s } false => { } }'%L)
sp('F_rec','if (n == 3) { return spin(n); } return n;',''); sp('F_recb','if (n == 3) { spin(n); } return n;','branch { true => { step(); } false => { } }')
sp('F_mut','if (n == 3) { return h(n); } return n;','',pre='int spin(int n);\nint h(int n) { return spin(n); }\n',prek='int32 h(int32 n) { ensures n != 3; }\n')
sp('F_div','if (n == 3) { ever(); } return n;','',pre='void ever(void) { while (1) { } }\n',prek='void ever() diverges { ensures 0 == 1; } by { loop { invariant 0 == 0; } }\n'); sp('F_divb','if (n == 3) { ever(); } return n;','branch { true => { step(); } false => { } }',pre='void ever(void) { while (1) { } }\n',prek='void ever() diverges { ensures 0 == 1; } by { loop { invariant 0 == 0; } }\n')
sp('F_divc','if (n == 3) { ever(); } return n;','',pre='void ever(void) { while (1) { } }\n',prek='void ever() { ensures 0 == 1; } by { loop { invariant 0 == 0; } }\n')
sp('F_ex','if (n == 3) { exit(0); } return n;','',pre='#include <stdlib.h>\n')
sp('F_thm','if (n == 3) { while (n == 3) { } } return n;','branch { true => { apply(tm(n)); loop { invariant n == 3; } } false => { } }',prek='theorem tm(n: int32) { ensures n == n by { close(); } }\n')
sp('F_loopens','if (n == 3) { while (n == 3) { } } return n;','branch { true => { loop ensuring { fact n != 3; } { invariant n == 3; } } false => { } }')
# proof through executes
cfd(O,'F_exec','int spin(int n) { if (n == 3) { while (n == 3) { } } return n; }\nint top(int (*f)(int)) { return f(3); }\nint go(void) { return top(spin); }','contract int32 K(int32 n) { ensures n != 3; }\nint32 spin(int32 n) diverges { ensures n == n; } by { step_until(function.exit); close(); }\ntheorem k() executes spin(int32 n) { ensures K(&spin) by { branch { true => { %s } false => { } } } }\nint32 top(int32 (*f)(int32)) { requires K(f); ensures 0 == 1; }\nint32 go() { ensures 0 == 1; } by { apply(k()); step(); close(); }'%L)
# true ones
T='int32 %s'
def t(n,c,k): cfd(O,'T_'+n,c,k)
t('down','int down(int n) { if (n > 0) { while (n > 0) { if (n == 1) { return 1; } n = n - 1; } } return 0; }','int32 down(int32 n) { ensures n > 0 implies result == 1; } by { branch { true => { loop { decreases n; invariant n > 0; } } false => { } } }')
t('div','int spin(int n) { if (n == 3) { while (n == 3) { } } return n; }','int32 spin(int32 n) diverges { ensures result != 3; } by { branch { true => { %s } false => { } } }'%L)
t('conc','int f(int n) { int i = 0; if (n == 3) { while (i < 2) { i = i + 1; } } return i; }','int32 f(int32 n) { ensures result <= 2; }')
t('conc2','int f(void) { int i = 0; while (i < 2) { i = i + 1; } return i; }','int32 f() { ensures result == 2; }')
t('for','int f(int n) { for (int i = 0; i < 10; i++) { if (i == n) { return 1; } } return 0; }','int32 f(int32 n) { requires 0 <= n and n < 10; ensures result == 1; } by { step(); step(); loop { decreases 10 - i; invariant 0 <= i and i <= 10; invariant i <= n; } }')
t('impossible','int f(int n) { if (n > 5) { if (n < 3) { while (1) { } } } return 1; }','int32 f(int32 n) { ensures result == 1; }')
t('two','int f(int n) { int i = 0; while (i < n) { i = i + 1; } while (i > 0) { i = i - 1; } return i; }','int32 f(int32 n) { requires 0 <= n; ensures result == 0; } by { step(); step(); loop { decreases n - i; invariant 0 <= i and i <= n; } loop { decreases i; invariant 0 <= i; } step(); close(); }')
t('rank_noexit','int f(int n) { while (n > 0) { n = n - 1; if (n == 0) { return 1; } } return 1; }','int32 f(int32 n) { ensures result == 1; } by { loop { decreases n; invariant n == n; } step(); close(); }')

G='#define X\n'
for k,(b,p) in {'l1':('again: if (n == 3) { goto again; } return n;',''),'l2':('again: if (n == 3) { goto again; } return n;','if n == 3 { step(); } else { step_until(function.exit); close(); }'),'l3':('again: if (n == 3) { goto again; } return n;','branch { true => { step(); } false => { } }'),'l4':('again: if (n == 3) { goto again; } return n;',L)}.items(): sp('F_g'+k,b,p)
for k,by in {'a':'cases { n == 3 => { %s } n != 3 => { step_until(function.exit); close(); } }'%L,'b':'if n == 3 { %s close(); } else { step_until(function.exit); close(); }'%L,'c':'if n != 3 { step_until(function.exit); close(); } else { %s }'%L,'d':'if n == 3 { %s step(); close(); } else { step_until(function.exit); close(); }'%L,'e':'have n == 3 or n != 3 by { close(); } if n == 3 { loop { invariant n == 3; } } else { }'}.items(): sp('F_ps'+k,'while (n == 3) { } return n;',by)
sp('F_brk','if (n == 3) { while (1) { if (n != 3) { break; } } } return n;','branch { true => { %s } false => { } }'%L); sp('F_cont','if (n == 3) { while (n == 3) { continue; } } return n;','branch { true => { %s } false => { } }'%L); sp('F_inner','if (n == 3) { while (n == 3) { while (n == 3) { } } } return n;','branch { true => { loop { invariant n == 3; maintain by { loop { invariant n == 3; } } } } false => { } }')
sp('F_badrank','if (n == 3) { while (n == 3) { } } return n;','branch { true => { loop { invariant n == 3; decreases n; } } false => { } }'); sp('F_void','if (n == 3) { int k = 0; while (n == 3) { if (k == 1) { return 0; } } } return n;','branch { true => { step(); step(); loop { invariant n == 3; invariant k == 0; } } false => { } }')
