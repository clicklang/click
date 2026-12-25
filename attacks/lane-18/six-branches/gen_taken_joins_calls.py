import os,glob
for f in glob.glob('*.click')+glob.glob('*.c'): os.remove(f)
C='''int s; int t; int u;
typedef void (*cb)(void);
void tk(void); void gv(void); void bump(int *d); void ck(int c); void cg(int c); void tkp(int *p);
void vt(void) { tk(); }
'''
K='''verifying "%s.c" as file;
spec enum Sh { A(int32), B(int32), }
extern void tk() { consumes file::s; }
extern void gv() { produces file::s; }
extern void bump(int32* d) { owns *d; }
extern void ck(int32 c) { if c != 0 { consumes file::s; } }
extern void cg(int32 c) { if c != 0 { produces file::s; } }
extern void tkp(int32* p) { consumes *p; }
void vt() { consumes file::s; }
contract void Taker() { consumes file::s; }
contract void Giver() { produces file::s; }
resource box(k: int32) { owns *&file::u; }
resource sh(p: int32*) { field m: Sh; match m { Sh::A(x) => { owns *p; fact *p == x; }, Sh::B(x) => { owns *p; fact *p == x; }, } }
'''
E='step_until(function.exit); close(); '
def P(n,body,cl,by,sig='int n',ksig='int32 n'):
    open(n+'.c','w').write(C+f'int f({sig}) {{ {body} }}\n'); open(n+'.click','w').write(K%n+f'int32 f({ksig}) {{ {cl} }} by {{ {by} }}\n')
own='consumes file::s; owns file::t; '
def fam(n,body,by,cl=own,fin=E,pre='',give=True,**k):
    P(n+'_F',body+' return s;',cl,by+fin,**k)
    P(n+'_T',body+' return t;',cl,by+fin,**k)
    if give: P(n+'_R',body+' gv(); return s;',cl,by+fin,**k)
st=lambda k:'step(); '*k
BE=lambda a,b,i='owns file::t;':f'branch ensuring {{ {i} }} {{ true => {{ {a} }} false => {{ {b} }} }} '
fam('plain','tk();','')
fam('arm1','if (n) { tk(); } else { ck(1); }',BE(st(1),st(1)))
fam('arm_t','if (n) { tk(); } else { vt(); }',BE(st(1),st(1)))
fam('nest','if (n) { if (n > 3) { tk(); } else { tk(); } } else { tk(); }',BE('step(); branch ensuring { owns file::t; } { true => { step(); } false => { step(); } } ' ,st(1)))
fam('nest2','if (n) { if (n > 3) { tk(); } else { tk(); } } else { tk(); }',BE('branch ensuring { owns file::t; } { true => { step(); } false => { step(); } } ' ,st(1)))
fam('ret','if (n) { return 0; } tk();','if n != 0 { '+E+'} else { ',fin=E+'} ')
fam('ret2','if (n) { tk(); return 0; } tk();','if n != 0 { '+E+'} else { ',fin=E+'} ')
fam('retbr','if (n) { return 0; } else { tk(); }','branch { true => { '+E+'} false => { step(); } } ')
fam('retbrens','if (n) { return 0; } else { tk(); }',BE(E,'step(); '))
fam('pif','if (n) { tk(); } else { tk(); }','if n != 0 ensuring { owns file::t; } then { step(); step(); } else { step(); step(); } ')
fam('before_loop','tk(); int i = 0; while (i < 2) { i = i + 1; }','step_until(loop(0).entry); loop { decreases 2 - i; invariant 0 <= i and i <= 2; } ')
fam('before_loopo','tk(); int i = 0; while (i < 2) { bump(&t); i = i + 1; }','step_until(loop(0).entry); loop { decreases 2 - i; invariant 0 <= i and i <= 2; owns file::t; } ')
P('in_loop_F','tk(); int i = 0; int r = 0; while (i < 2) { r = s; i = i + 1; } return 0;',own,'step_until(loop(0).entry); loop { decreases 2 - i; invariant 0 <= i and i <= 2; } '+E)
P('in_loop_T','tk(); int i = 0; int r = 0; while (i < 2) { r = t; i = i + 1; } return 0;',own,'step_until(loop(0).entry); loop { decreases 2 - i; invariant 0 <= i and i <= 2; } '+E)
fam('after_loop','int i = 0; while (i < 2) { bump(&s); i = i + 1; } tk();','step_until(loop(0).entry); loop { decreases 2 - i; invariant 0 <= i and i <= 2; owns file::s; } ')
fam('cyc_loop','int i = 0; while (i < 2) { tk(); gv(); i = i + 1; } tk();','step_until(loop(0).entry); loop { decreases 2 - i; invariant 0 <= i and i <= 2; owns file::s; } ')
fam('unroll','int i = 0; while (i < 1) { tk(); i = i + 1; }','')
# several exits
for nm,l in (('brk','while (i < 2) { if (n == i) { tk(); goto out; } i = i + 1; } tk(); out: ;'),('brk2','while (1) { if (n == i) { tk(); break; } if (i >= 2) { tk(); break; } i = i + 1; }')):
    inv='step_until(loop(0).entry); loop { decreases 2 - i; invariant 0 <= i and i <= 2; owns file::s; } '
    if nm=='brk': inv=inv.rstrip()[:-1]+' otherwise { step(); step(); } } '
    fam(nm,'int i = 0; '+l,inv,cl='consumes file::s; owns file::t; ')
fam('brkgive','int i = 0; while (i < 2) { if (n == i) { tk(); gv(); break; } i = i + 1; } tk();','step_until(loop(0).entry); loop { decreases 2 - i; invariant 0 <= i and i <= 2; owns file::s; } ')
P('brkgive_K','int i = 0; while (i < 2) { if (n == i) { tk(); gv(); break; } i = i + 1; } return s;',own,'step_until(loop(0).entry); loop { decreases 2 - i; invariant 0 <= i and i <= 2; owns file::s; } '+E)
# switch, conditional contract, alias, callback, verified callee
fam('sw','switch (n) { case 0: tk(); break; default: tk(); }','if n == 0 { '+E+'} else { ',fin=E+'} ')
fam('cond1','ck(1);','')
fam('condn','ck(n);','',cl='requires n != 0; '+own)
P('condu_F','ck(n); return s;',own,E); P('condu_T','ck(n); return t;',own,'if n != 0 { '+E+'} else { '+E+'} ')
P('condu_G','ck(n); if (n == 0) { return s; } return 0;',own,'if n == 0 { '+E+'} else { '+E+'} ')
P('condgive_T','if (n) { ck(1); cg(1); } else { t = 2; } return s;',own,BE(st(2),st(1),'owns file::t; owns file::s;')+E)
fam('callee','vt();','')
fam('alias','tkp(p);','',cl='requires p == &file::s; '+own,sig='int n, int *p',ksig='int32 n, int32* p')
CBS=dict(sig='int n, void (*c)(void)',ksig='int32 n, void (*c)()')
fam('callb','c();','',cl='requires Taker(c); '+own,**CBS)
fam('callbarm','if (n) { c(); } else { tk(); }',BE(st(1),st(1)),cl='requires Taker(c); '+own,**CBS)
P('callbgive_T','if (n) { c(); gv(); } else { t = 2; } return s;','requires Taker(c); '+own,BE(st(2),st(1),'owns file::t; owns file::s;')+E,**CBS)
# with and match
fam('with','tk();','with (box(0)) { step(); } ',cl=own+'owns box(0); ')
fam('withbr','if (n) { tk(); } else { tk(); }','with (box(0)) { '+BE(st(1),st(1))+'} ',cl=own+'owns box(0); ')
M=lambda a:'match h.m { Sh::A(x) => { '+a+'}, Sh::B(x) => { '+a+'}, } '
fam('match','tk();',M(E),sig='int n, int *o',ksig='int32 n, int32* o',cl=own+'owns h: sh(o); ',fin='')
fam('matchens','tk();','match h.m ensuring { owns h: sh(o); owns file::t; } { Sh::A(x) => { step(); }, Sh::B(x) => { step(); }, } ',sig='int n, int *o',ksig='int32 n, int32* o',cl=own+'owns h: sh(o); ')
# correct joins the first head refused
P('give1_T','if (n) { tk(); gv(); } else { t = 2; } return s;',own,BE(st(2),st(1),'owns file::t; owns file::s;')+E)
P('give2_T','if (n) { t = 1; } else { tk(); gv(); } return s;',own,BE(st(1),st(2),'owns file::t; owns file::s;')+E)
P('one_T','if (n) { tk(); } else { t = 2; } return t;',own,BE(st(1),st(1))+E)
P('one_F','if (n) { tk(); } else { t = 2; } return s;',own,BE(st(1),st(1))+E)
P('two_F','if (n) { t = 2; } else { tk(); } return s;',own,BE(st(1),st(1))+E)
P('onev_F','if (n) { tk(); } else { t = 2; } if (n) { return 0; } return s;',own,BE(st(1),st(1))+'if n != 0 { '+E+'} else { '+E+'} ')
