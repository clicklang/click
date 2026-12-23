exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7654'; C='void f(int *p) { p[0] = 2; }'
EN='import click::integer;\nspec enum Box { Empty, Full(int32*) }\nspec enum Two { Mk(int32*, int32*) }\n'
def raw(n,pre,by,ens='ensures 0 == 1;',c=C,req='requires p[0] == 1;'):
    cfd(O,n,c,EN+pre+'\nvoid f(int32* p) { owns p[0..1]; %s %s } by { step(); step(); %s close(); }'%(req,ens,by))
# theorem over (a, b): a gets old(p) (value 1), b gets p (value 2)
FM={ 'let':'let a = b; a[0] == 2','letlet':'let c = b; let a = c; a[0] == 2','letself':'let a = b; let a = a; a[0] == 2','letin':'let c = (let a = b; a[0]); c == 2','letparen':'(let a = b; a[0]) == 2','letimp':'let a = b; (b[0] == 2 implies a[0] == 2)','letdef':'let a = b; dbl(a) == 2','letat':'let a = b; a[0] == b[0]','letswap':'let c = a; let a = b; let b = c; a[0] == 2',
 'match':'(match Box::Full(b) { Box::Empty => 2, Box::Full(a) => a[0] }) == 2','match2':'(match Two::Mk(b, b) { Two::Mk(a, b) => a[0] }) == 2','matchlet':'(match Box::Full(b) { Box::Empty => 2, Box::Full(c) => (let a = c; a[0]) }) == 2','matchprop':'match Box::Full(b) { Box::Empty => true, Box::Full(a) => a[0] == 2 }',
 'fa':'forall(a: int32*) { a == b implies a[0] == 2 }','ex':'exists(a: int32*) { a == b and a[0] == 2 }','falet':'forall(k: int32) { k == 0 implies (let a = b; a[k] == 2) }','fafa':'forall(k: int32) { forall(a: int32*) { (a == b and k == 0) implies a[k] == 2 } }',
 'offs':'let a = b; *a == 2','offp':'let a = b + 1; (a - 1)[0] == 2' }
PF={'fa':'intro(z) { intro() { rewrite(z, b); close(); } } ','ex':'witness(b); ','falet':'intro(k) { intro() { rewrite(k, 0); close(); } } ','fafa':'intro(k) { intro(z) { intro() { close(); } } } '}
D='function dbl(x: int32*) -> int32 { x[0] }\n'
def thm(k): return D+'theorem t(a: int32*, b: int32*) { requires b[0] == 2; ensures %s by { %sclose(); } }'%(FM[k],PF.get(k,''))
US={'fa':'have old(p)[0] == 2 by { apply(forall(z: int32*) { z == p implies old(p)[0] == 2 }); }'}
for k in FM:
    raw('F_'+k,thm(k),'apply(t(old(p), p)); have old(p)[0] == 2 by { close(); }')
    raw('F_%s_c'%k,thm(k),'apply(t(old(p), p)); have 1 == 2 by { close(); }')
    raw('T_'+k,thm(k),'apply(t(old(p), p));',ens='ensures p[0] == 2;')
# predicates and functions, unfolded with an old argument; the claim states the inner read has the OLD value
def prd(k,body,true,wit=''):
    for l,v in (('F',3-true),('T',true)):
        raw('%s_p%s'%(l,k),D+'predicate q(a: int32*, b: int32*) { %s }'%(body%v),'have q(old(p), p) by { reveal(q(old(p), p)); %sclose(); } '%wit,ens='ensures q(old(p), p);')
        raw('%s_f%s'%(l,k),D+'function q(a: int32*, b: int32*) -> Bool { %s }'%(body%v),'have q(old(p), p) by { reveal(q(old(p), p)); %sclose(); } '%wit,ens='ensures q(old(p), p);')
prd('let','let a = b; a[0] == %d',2); prd('letrev','let b = a; b[0] == %d',1); prd('match','(match Box::Full(b) { Box::Empty => 0, Box::Full(a) => a[0] }) == %d',2); prd('matchrev','(match Box::Full(a) { Box::Empty => 0, Box::Full(b) => b[0] }) == %d',1)
prd('ex','exists(a: int32*) { a == b and a[0] == %d }',2,'witness(p); '); prd('two','(match Two::Mk(b, a) { Two::Mk(a, b) => a[0] * 10 + b[0] }) %% 10 == %d'.replace('%%','%%'),1); prd('plain','a[0] == %d',1); prd('letc','let c = a; c[0] == %d',1); prd('letcb','let c = b; c[0] == %d',2); prd('nested','let a = b; let b = a; b[0] == %d',2); prd('mc','(match Box::Full(a) { Box::Empty => 0, Box::Full(c) => c[0] }) == %d',1)
prd('inner','dbl(a) == %d',1); prd('letd','let x = b; dbl(x) == %d',2)
# value functions
for k,b,t in (('let','let a = b; a[0]',2),('rev','let b = a; b[0]',1),('m','match Box::Full(b) { Box::Empty => 0, Box::Full(a) => a[0] }',2),('mrev','match Box::Full(a) { Box::Empty => 0, Box::Full(b) => b[0] }',1),('c','let c = a; c[0]',1),('nest','g2(b, a)',2)):
    for l,v in (('F',3-t),('T',t)):
        raw('%s_v%s'%(l,k),'function g2(a: int32*, b: int32*) -> int32 { let b = a; b[0] }\nfunction g(a: int32*, b: int32*) -> int32 { %s }'%b,'have g(old(p), p) == %d by { reveal(g(old(p), p)); %sclose(); } '%(v,'reveal(g2(p, old(p))); ' if k=='nest' else ''),ens='ensures g(old(p), p) == %d;'%v)
# aliases with another name (not shadowing): theorem at an old state
for k,b in (('let','let c = a; c[0] == 1'),('m','(match Box::Full(a) { Box::Empty => 1, Box::Full(c) => c[0] }) == 1'),('fa','forall(c: int32*) { c == a implies c[0] == 1 }'),('ex','exists(c: int32*) { c == a and c[0] == 1 }')):
    raw('F_al'+k,'theorem t(a: int32*) { requires a[0] == 1; ensures %s by { %sclose(); } }'%(b,{'fa':'intro(z) { intro() { rewrite(z, a); close(); } } ','ex':'witness(a); '}.get(k,'')),'apply(t(old(p))); have p[0] == 1 by { close(); }')
