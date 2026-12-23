exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7654q'
def t(n,params,clauses,args,req='requires p[0] == 1;',ens='p[0] == 2',pre='',by='close();',post='',body='p[1] = 2;',k='T',sig='int32* p',cs='int *p',ow='owns p[0..4];'):
    cfd(O,'%s_%s'%(k,n),'void f(%s) { %s }\n'%(cs,body),'import click::separation;\n'+pre+'theorem t(%s) { %s by { %s } }\nvoid f(%s) { %s %s ensures %s; } by { step_until(function.exit); apply(t(%s)); %s close(); }\n'%(params,clauses,by,sig,ow,req,ens,args,post))
AB='a: int32*, b: int32*'
R='requires p[0] == 1;'; E='p[0] == old(p[0])'
t('plain',AB,'requires a[0] == b[0]; ensures b[0] == a[0]','old(p), p',ens=E)
t('nn',AB,'requires a != 0; requires a[0] == b[0]; ensures b[0] == a[0]','old(p), p',req=R+' requires p != 0;',ens=E)
t('nnb',AB,'requires b != 0; requires a[0] == b[0]; ensures b[0] == a[0]','old(p), p',req=R+' requires p != 0;',ens=E)
t('nnens',AB,'requires a[0] == b[0]; ensures a == 0 or b[0] == a[0]','old(p), p',ens=E,req=R+' requires p != 0;')
t('view',AB,'requires viewable(b[0..1]); requires a[0] == b[0]; ensures b[0] == a[0]','old(p), p',ens=E)
t('load',AB,'requires defined(b[0]); requires a[0] == b[0]; ensures b[0] == a[0]','old(p), p',ens=E)
t('n',AB+', n: int32','requires 0 <= n and n < 4; requires forall (i: int32) { 0 <= i and i < 4 and i != 1 implies a[i] == b[i] }; requires n != 1; ensures b[n] == a[n]','old(p), p, 2',ens='p[2] == old(p[2])',by='instantiate(forall (i: int32) { 0 <= i and i < 4 and i != 1 implies a[i] == b[i] }, n); close();',post='')
t('sepq',AB+', q: int32*','requires separate(memory(a[0..4]), memory(q[0..1])); requires a[0] == b[0]; ensures b[0] == a[0]','old(p), p, q',ens=E,sig='int32* p, int32* q',cs='int *p, int *q',ow='owns p[0..4]; owns q[0..1];')
t('eq_true',AB,'requires a == b; requires a[0] == b[0]; ensures b[0] == a[0]','old(p), p',ens=E)
t('off',AB,'requires (a + 2)[0] == b[2]; ensures (b + 2)[0] == a[2]','old(p), p',ens='p[2] == old(p[2])')
P='predicate same(a: int32*, b: int32*, i: int32) { a[i] == b[i] }\npredicate nz(a: int32*) { a != 0 and a[0] == 1 }\n'
t('pred',AB,'requires same(a, b, 0); ensures same(b, a, 0)','old(p), p',pre=P,ens='same(p, old(p), 0)',by='reveal(same(a, b, 0)); reveal(same(b, a, 0)); close();') 
t('prednz',AB,'requires nz(a); requires a[0] == b[0]; ensures b[0] == 1','old(p), p',pre=P,ens='p[0] == 1',by='reveal(nz(a)); close();',req=R+' requires p != 0; requires nz(p);')
t('ptrval','a: int32**, b: int32**','requires a[0] == b[0]; ensures b[0] == a[0]','old(q), q',cs='int **q, int *p',sig='int32** q, int32* p',ow='owns q[0..1]; owns p[0..4];',ens='q[0] == old(q[0])',req='')
t('ptrdeep','a: int32**, b: int32**','requires a[0][0] == b[0][0]; ensures b[0][0] == a[0][0]','old(q), q',cs='int **q, int *p',sig='int32** q, int32* p',ow='owns q[0..1]; owns p[0..4]; requires q[0] == p;',ens='p[0] == old(p[0])',req='')
t('one','a: int32*, b: int32*','requires a == b; ensures a[0] == b[0]','p, p',ens='p[1] == 2'); t('oneold','a: int32*, b: int32*','requires a == b; ensures a[0] == b[0]','old(p), old(p)',ens='p[1] == 2')
t('mix','a: int32*, b: int32*, q: int32*','requires b == q; requires a[0] == b[0]; ensures q[0] == a[0]','old(p), p, p',ens=E)
