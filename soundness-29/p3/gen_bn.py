exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7659'; C='void set(int *p) { p[0] = 7; }\n'
P='import click::integer;\nspec enum Pair { Empty, Both(int32, int32) }\nspec enum One { No, Yes(uint8) }\n'
def th(n,req,ens,by='close();',sig='x: Pair, y: Pair',pre=''):
    cfd(O,n,C,P+pre+'theorem t(%s) { %s ensures %s by { %s } }\nvoid set(int32* p) { owns p[0..1]; ensures p[0] == 7; }'%(sig,req,ens,by))
RQ='requires x == y;'
def tf(n,f,t,**k): 
    for l,e in (('F',f),('T',t)): th('%s_%s'%(l,n),k.get('req',RQ),e,k.get('by','close();'),k.get('sig','x: Pair, y: Pair'),k.get('pre',''))
tf('ex','exists(x: uint8) { exists(y: uint8) { x == y and x == 3u8 and y == 4u8 } }','exists(x: uint8) { exists(y: uint8) { x == 3u8 and y == 4u8 } }',by='witness(3u8); witness(4u8); close();')
tf('fa','forall(x: uint8) { forall(y: uint8) { x == y } }','forall(x: uint8) { forall(y: uint8) { x == y implies y == x } }',by='intro(x) { intro(y) { close(); } }')
th('T_fa2',RQ,'forall(x: uint8) { forall(y: uint8) { x == y implies y == x } }','intro(x) { intro(y) { intro() { close(); } } }')
th('F_fai',RQ,'forall(x: uint8) { forall(y: uint8) { x == y } }','intro(a) { intro(b) { close(); } }'); th('F_fai2',RQ,'forall(a: uint8) { forall(b: uint8) { a == b } }','intro(x) { intro(y) { close(); } }'); th('F_fai3',RQ,'forall(a: uint8) { forall(b: uint8) { a == b } }','intro(x) { intro(y) { have x == y by { close(); } close(); } }')
tf('let','(let x = 3; let y = 4; x == y)','(let x = 3; let y = 4; x != y)'); tf('letv','(let x = 3; (let y = 4; (if x == y { 1 } else { 0 }))) == 1','(let x = 3; (let y = 4; (if x == y { 1 } else { 0 }))) == 0')
tf('all','(0..3).all(|x| { (0..3).all(|y| { x == y }) })','(0..3).all(|x| { (0..3).all(|y| { x < 3 }) })'); tf('any','(0..3).any(|x| { x == 5 })','(0..3).any(|x| { x == 2 })')
tf('m','(match One::Yes(3u8) { One::No => 0u8, One::Yes(x) => x }) == 4u8','(match One::Yes(3u8) { One::No => 0u8, One::Yes(x) => x }) == 3u8'); tf('mm','(match Pair::Both(3, 4) { Pair::Empty => 0, Pair::Both(x, y) => (if x == y { 1 } else { 0 }) }) == 1','(match Pair::Both(3, 4) { Pair::Empty => 0, Pair::Both(x, y) => (if x == y { 1 } else { 0 }) }) == 0')
tf('lam','(|x: int32, y: int32| -> int32 { if x == y { 1 } else { 0 } })(3, 4) == 1','(|x: int32, y: int32| -> int32 { if x == y { 1 } else { 0 } })(3, 4) == 0')
tf('sum','(0..3).fold(0, |a, x| { a + (if x == y { 1 } else { 0 }) }) == 3','(0..3).fold(0, |a, x| { a + (if x == 1 { 1 } else { 0 }) }) == 1')
# only one name shadowed: y outer Pair compared with inner uint8 must be a type error or false
th('F_one',RQ,'forall(x: uint8) { x == y }','intro(x) { close(); }'); th('F_onelet',RQ,'(let x = 3; x == y)')
# binder of a datatype shadowing
tf('dt','forall(x: Pair) { x == y }','forall(x: Pair) { x == y implies y == x }',by='intro(z) { close(); }'); th('F_dtlet',RQ,'(let x = Pair::Empty; x == y)'); th('T_dtlet',RQ,'(let z = Pair::Empty; z == Pair::Empty)'); th('F_dtlet2',RQ,'(let x = Pair::Empty; let y = Pair::Both(1, 2); x == y)'); th('F_dtm',RQ,'forall(z: Pair) { match z { Pair::Empty => true, Pair::Both(x, y) => (if x == y { true } else { false }) } }','intro(z) { close(); }')
# restore after the scope
th('T_after',RQ,'(let x = 3; x == 3) and x == y'); th('F_after',RQ,'(let x = 3; x == 3) and (let x = 4; let y = 5; x == y)'); th('T_self','requires x == Pair::Both(3, 4);','(match x { Pair::Empty => 0, Pair::Both(x, y) => x }) == 3',by='rewrite(x, Pair::Both(3, 4)); close();'); th('F_self','requires x == Pair::Both(3, 4);','(match x { Pair::Empty => 0, Pair::Both(x, y) => x }) == 4',by='rewrite(x, Pair::Both(3, 4)); close();')
# proof binders
th('F_ob','requires x == y; requires exists(a: uint8) { exists(b: uint8) { a == 3u8 and b == 4u8 } };','3u8 == 4u8','let x = obtain(exists(a: uint8) { exists(b: uint8) { a == 3u8 and b == 4u8 } }); let y = obtain(exists(b: uint8) { x == 3u8 and b == 4u8 }); have x == y by { close(); } close();')
th('F_pm',RQ,'forall(p: Pair) { match p { Pair::Empty => true, Pair::Both(a, b) => a == b } }' if 0 else 'eqs(Pair::Both(3, 4)) == 1','reveal(eqs(Pair::Both(3, 4))); close();',pre='function eqs(p: Pair) -> int32 { match p { Pair::Empty => 1, Pair::Both(x, y) => (if x == y { 1 } else { 0 }) } }\n')
th('F_pm2','requires x == y; requires w != Pair::Empty;','1 == 2','match w { Pair::Empty => { close(); } Pair::Both(x, y) => { have x == y by { close(); } close(); } }',sig='x: Pair, y: Pair, w: Pair'); th('F_pm3','requires x == y;','all(w)','match w { Pair::Empty => { reveal(all(Pair::Empty)); close(); } Pair::Both(x, y) => { have x == y by { close(); } reveal(all(Pair::Both(x, y))); close(); } }',sig='x: Pair, y: Pair, w: Pair',pre='predicate all(p: Pair) { (match p { Pair::Empty => 0, Pair::Both(a, b) => a - b }) == 0 }\n')
# functions, predicates whose datatype parameter is shadowed
for l,v in (('F',1),('T',0)):
    th('%s_fnlet'%l,'','g(Pair::Empty, Pair::Empty) == %d'%v,'reveal(g(Pair::Empty, Pair::Empty)); close();',pre='function g(x: Pair, y: Pair) -> int32 { let x = 3; let y = 4; if x == y { 1 } else { 0 } }\n')
    th('%s_prfa'%l,'','q(Pair::Empty, Pair::Empty)','reveal(q(Pair::Empty, Pair::Empty)); intro(a) { intro(b) { %sclose(); } }'%('' if v else 'intro() { ')+('' if v else ' }'),pre='predicate q(x: Pair, y: Pair) { forall(x: uint8) { forall(y: uint8) { %s } } }\n'%('x == y' if v else 'x == y implies y == x'))
# contract lets and resource fields
def rs(n,facts,field='v: int32',fold='{ v: 7 }',own='owns p[0..1]; fact p[0] == v;'):
    cfd(O,n,C,P+'resource cell(p: int32*) { field %s; %s %s }\nvoid set(int32* p) { consumes p[0..1]; produces made: cell(p); } by { step(); let made = fold(cell(p), %s); step_until(function.exit); close(); }'%(field,own,facts,fold))
for k,f,t in (('fa','forall(v: int32) { v == 7 }','forall(v: int32) { v == v }'),('ex','exists(v: uint8) { v == 9u8 and v == 7u8 }','exists(v: uint8) { v == 9u8 }'),('let','(let v = 1; v) == 7','(let v = 1; v) == 1'),('m','(match One::Yes(3u8) { One::No => 7u8, One::Yes(v) => v }) == 7u8','(match One::Yes(3u8) { One::No => 7u8, One::Yes(v) => v }) == 3u8'),('all','(0..3).all(|v| { v == 7 })','(0..3).all(|v| { v < 3 })'),('fold','(0..3).fold(0, |a, v| { v }) == 7','(0..3).fold(0, |a, v| { v }) == 2'),('foldacc','(0..3).fold(0, |v, a| { v + 1 }) == 8','(0..3).fold(0, |v, a| { v + 1 }) == 3'),('lam','(|v: int32| -> int32 { v })(1) == 7','(|v: int32| -> int32 { v })(1) == 1')):
    rs('F_r_'+k,'fact %s;'%f); rs('T_r_'+k,'fact %s;'%t)
for l,v in (('F',7),('T',1)):
    rs('%s_r_dt'%l,'fact (let v = Pair::Both(1, 2); (match v { Pair::Empty => 0, Pair::Both(a, b) => a })) == %d;'%v,field='v: Pair',fold='{ v: Pair::Both(7, 7) }',own='owns p[0..1];')
    rs('%s_r_lt'%l,'let v = 1; fact v == %d;'%v)
    rs('%s_r_it'%l,'forall(v: int32) where 0 <= v and v < 1 { owns q[v..v + 1]; } fact v == 7;' if 0 else 'let w = (let v = 1; v); fact w == %d;'%v)
# contract-level let shadows
def ct(n,c,k): cfd(O,n,c,P+k)
for l,v in (('F',7),('T',1)):
    ct('%s_c_let'%l,'int f(int v) { return v; }','int32 f(int32 v) { requires v == 7; let v = 1; ensures v == %d; }'%v); ct('%s_c_letw'%l,'int f(int v) { return v; }','int32 f(int32 v) { requires v == 7; let k: int32 where (let v = 1; v) == k; ensures k == %d; }'%v)
O='7659b'
# chained lets: the second binder
for l,v in (('F',7),('T',1)):
    for k,b in (('2','(let a = 3; let v = 1; v == %d)'),('3','(let a = 3; let b = 4; let v = 1; v == %d)'),('1','(let v = 1; v == %d)'),('2v','(let a = 3; let v = 1; v) == %d'),('2t','(let a = 3; let v: int32 = 1; v == %d)'),('par','(let a = 3; (let v = 1; v == %d))'),('imp','0 == 0 implies (let a = 3; let v = 1; v == %d)'),('naked','let a = 3; let v = 1; v == %d'),('fa','forall(k: int32) { k == 0 implies (let a = k; let v = 1; v == %d) }'),('if','(if 0 == 0 { let v = 1; v } else { 1 }) == %d'),('mlet','(match One::Yes(1u8) { One::No => 1, One::Yes(a) => (let v = 1; v) }) == %d'),('foldlet','(0..3).fold(0, |a, b| { let v = 1; v }) == %d'),('alllet','(0..3).all(|b| { let v = 1; v == %d })')):
        rs('%s_ch%s'%(l,k),'fact %s;'%(b%v))
th('F_ch2',RQ,'(let a = 3; let x = Pair::Empty; let b = 1; let y = Pair::Both(1, 2); x == y)'); th('F_ch3',RQ,'let x = Pair::Empty; let y = Pair::Both(1, 2); x == y'); th('T_ch3',RQ,'let x = Pair::Empty; let y = Pair::Empty; x == y'); th('T_ch4','','let x = 3; let y = 4; x != y'); th('T_ch5','','let a = 3; let b = 4; a != b'); th('T_ch6',RQ,'let x = 3; x == 3'); th('T_ch7',RQ,'let a = 3; let x = 4; x == 4'); th('T_ch8',RQ,'(let x = 3; (let y = 4; x != y))')
th('T_ch9',RQ,'let y = 4; let x = 3; x != y')
O='7659c'
for l,v in (('F',7),('T',1)):
    for k,b in (('r','(let v = 1; %d == v)'),('rn','let v = 1; %d == v'),('rl','(let v = 1; v < %d + 0 - 0)' if 0 else '(let v = 1; %d - v == 0)'),('and','(let v = 1; (v == 1 and %d == v))'),('and2','(let v = 1; v == 1 and %d == v)'),('imp','(let v = 1; v == 1 implies %d == v)'),('ne','(let v = 1; v != %d - v + 1)' if 0 else '(let v = 1; %d <= v)')):
        rs('%s_%s'%(l,k),'fact %s;'%(b%v))
        # C parameter and theorem parameter of machine type
        th('%s_t%s'%(l,k),'requires v == 7;',b%v,sig='v: int32')
        cfd(O,'%s_e%s'%(l,k),'int f(int v) { return v; }\n','int32 f(int32 v) { requires v == 7; ensures %s; }'%(b%v))
        cfd(O,'%s_g%s'%(l,k),'int v;\nint f(void) { return v; }\n','int32 f() { owns v; requires v == 7; ensures %s; }'%(b%v))
th('F_ptr','requires b[0] == 2;','let a = b; 1 == a[0]',sig='a: int32*, b: int32*')
