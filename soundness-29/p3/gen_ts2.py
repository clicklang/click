exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7654o'
def t(n,params,clauses,args,pre='',k='F',ens='p[0] == 1',c='int g; void f(int *p) { *p = 2; }',sig='int32* p',ow='owns p[0..1];',by='close();',post=''):
    cfd(O,'%s_%s'%(k,n),c+'\n','import click::integer;\n'+pre+'theorem t(%s) { %s by { %s } }\nvoid f(%s) { %s requires p[0] == 1; ensures %s; } by { step_until(function.exit); have separate_ok: 1 == 1 by { close(); } apply(t(%s)); %s close(); }\n'.replace('have separate_ok: 1 == 1 by { close(); } ','')%(params,clauses,by,sig,ow,ens,args,post))
AB='a: int32*, b: int32*'
E='requires a == b; ensures '
ID='function id(x: int32*) -> int32* { x }\n'

ID='function id(x: int32*) -> int32* { x }\n'
I='intro() { intro() { rewrite(r, a); close(); } }'
t('qr1','a: int32*','ensures forall (r: int32*) { r == a implies r[0] == a[0] }','old(p)',by='intro() { intro() { rewrite(z, a); close(); } }',post='instantiate(forall (r: int32*) { r == p implies r[0] == old(p[0]) }, p);')
for i,(nm,v) in enumerate([('r',I),('r2','intro() { intro() { close(); } }'),('r3','intro() { intro(h) { rewrite(h); close(); } }'),('r4','close();')]):
    t('qr1'+nm,'a: int32*','ensures forall (r: int32*) { r == a implies r[0] == a[0] }','old(p)',by=v,post='instantiate(forall (r: int32*) { r == p implies r[0] == old(p[0]) }, p);')
    t('qr1o'+nm,'a: int32*','ensures forall (r: int32*) { r == a implies r[0] == a[0] }','old(p)',by=v,post='instantiate(forall (r: int32*) { r == old(p) implies r[0] == old(p[0]) }, p); have p[0] == old(p[0]) by { close(); }')
    t('qrq'+nm,'a: int32*','requires a[0] == 1; ensures forall (r: int32*) { r == a implies r[0] == 1 }','old(p)',by=v,post='instantiate(forall (r: int32*) { r == p implies r[0] == 1 }, p);')
    t('ex'+nm,'a: int32*','ensures exists (r: int32*) { r == a and r[0] == a[0] }','old(p)',by='witness(a); close();')
    t('qp'+nm,'a: int32*','ensures ev(a)','old(p)','predicate ev(a: int32*) { forall (r: int32*) { r == a implies r[0] == a[0] } }\n',by='reveal(ev(a)); '+v,post='reveal(ev(old(p))); instantiate(forall (r: int32*) { r == p implies r[0] == old(p[0]) }, p);')
EN='spec enum Bx { Mk(int32*) }\n'
t('en1','a: int32*, b: Bx','requires (match b { Bx::Mk(r) => r }) == a; ensures (match b { Bx::Mk(r) => r[0] }) == a[0]','old(p), Bx::Mk(p)',EN); t('en2','a: int32*, b: Bx','requires b == Bx::Mk(a); ensures (match b { Bx::Mk(r) => r[0] }) == a[0]','old(p), Bx::Mk(p)',EN); t('en3','b: Bx, c: Bx','requires b == c; ensures (match b { Bx::Mk(r) => r[0] }) == (match c { Bx::Mk(s) => s[0] })','Bx::Mk(old(p)), Bx::Mk(p)',EN); t('en4','b: Bx, k: int32','requires (match b { Bx::Mk(r) => r[0] }) == k; ensures (match b { Bx::Mk(r) => r[0] }) == k','Bx::Mk(old(p)), 1',EN,post='have (match Bx::Mk(p) { Bx::Mk(r) => r[0] }) == 1 by { close(); }'); t('en5','b: Bx','ensures (match b { Bx::Mk(r) => r[0] }) == rdx(b)','Bx::Mk(old(p))',EN+'function rdx(b: Bx) -> int32 { match b { Bx::Mk(r) => r[0] } }\n')
EF='spec enum Bx { Mk(int32*) }\nfunction rdx(b: Bx) -> int32 { match b { Bx::Mk(r) => r[0] } }\n'
t('en6','a: int32*','ensures rdx(Bx::Mk(a)) == a[0]','old(p)',EF); t('en7','a: int32*, b: int32*','requires a == b; ensures rdx(Bx::Mk(a)) == rdx(Bx::Mk(b))','old(p), p',EF); t('en8','a: int32*, b: Bx','requires b == Bx::Mk(a); ensures rdx(b) == a[0]','old(p), Bx::Mk(p)',EF)
t('n1','a: int32*, b: int32*, c: int32*','requires a == b; requires b == c; ensures a[0] == c[0]','old(p), p, p'); t('n2','a: int32*, b: int32*, c: int32*','requires a == b; requires b == c; ensures a[0] == c[0]','old(p), q, p',c='void f(int *p, int *q) { *p = 2; }',sig='int32* p, int32* q',ow='owns p[0..1]; requires p == q;'); t('n3','a: int32*, m: uint64, b: int32*','requires (a as uint64) == m; requires (b as uint64) == m; ensures a[0] == b[0]','old(p), (p as uint64), p'); t('n4','a: int32*, b: int32*, n: int32','requires a == b + n; requires n == 0; ensures a[0] == b[0]','old(p), p, 0')
t('rec','a: int32*, b: int32*','requires eqp(a, b, 1); ensures a[0] == b[0]','old(p), p','predicate eqp(x: int32*, y: int32*, n: int32) { n > 0 and x == y }\n',by='reveal(eqp(a, b, 1)); close();'); t('recsw','a: int32*, b: int32*','requires eqp(a, b, 1); ensures a[0] == b[0]','old(p), p','predicate eqq(x: int32*, y: int32*) { y == x }\npredicate eqp(x: int32*, y: int32*, n: int32) { n > 0 and eqq(y, x) }\n',by='reveal(eqp(a, b, 1)); reveal(eqq(b, a)); close();')
t('lem','a: int32*, b: int32*','requires b[0] == a[0]; ensures a[0] == b[0]','old(p), p',pre='theorem u(a: int32*, b: int32*) { requires a == b; ensures b[0] == a[0] by { close(); } }\n',post='')
# theorem application inside a theorem at two-state is via params: chain
t('chain','a: int32*, b: int32*, k: int32','requires a == b; requires b[0] == k; ensures a[0] == k','old(p), p, 2',ens='old(p[0]) == 2')
# fields through separate parameter; at() points
AT='void f(int *p) { *p = 2; *p = 3; }\n'
for i,(x,y) in enumerate([('at(statement(1).entry, p)','p'),('p','at(statement(1).entry, p)'),('old(p)','at(statement(1).entry, p)'),('at(function.entry, p)','p')]):
    cfd(O,'F_at%d'%i,AT,'theorem t(a: int32*, b: int32*) { requires a == b; ensures a[0] == b[0] by { close(); } }\nvoid f(int32* p) { owns p[0..1]; requires p[0] == 1; ensures 0 == 1; } by { step(); step_until(function.exit); apply(t(%s, %s)); close(); }\n'%(x,y))
# have-forms outside theorems
for i,h in enumerate(['forall (a: int32*) { a == p implies a[0] == p[0] }','old(p) == p','forall (a: int32*, b: int32*) { a == b implies a[0] == b[0] }']):
    cfd(O,'F_hv%d'%i,'void f(int *p) { *p = 2; }\n','predicate q(a: int32*, b: int32*) { a == b implies a[0] == b[0] }\nvoid f(int32* p) { owns p[0..1]; requires p[0] == 1; ensures p[0] == 1; } by { have q(p, p) by { reveal(q(p, p)); close(); } step_until(function.exit); have q(old(p), p) by { %s } reveal(q(old(p), p)); close(); }\n'%['close();','reveal(q(old(p), p)); close();','rewrite(p, old(p)); close();'][i])
