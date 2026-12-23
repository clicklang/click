import os
R0='/tmp/claude-0/s/559362094638/scratchpad/p3/'
def cfd(d,n,c,k):
    p=R0+d+'/'+n; os.makedirs(p, exist_ok=True)
    if c: open(p+'/p.c','w').write(c+'\n'); k=k.replace('//V','verifying "p.c";')
    open(p+'/p.click','w').write(k+'\n'); open(p+'/e','w').write(n)
I='int g(int **pp, int *q, int i, int j) { int *r = *pp; r[i] = 1; q[j] = 2; return r[i]; }'
E='//V\nint32 g(int32** pp, int32* q, int32 i, int32 j) { views pp[0..1]; owns q[0..4]; requires 0 <= i and i < 4; requires 0 <= j and j < 4; requires *pp == q; requires i != j; ensures result == 1; } by { %s }'
for n,b in {'a':'step(); step(); have q[i] == 1 by { rewrite(q == r); close(); } step(); have q[i] == 1 by { close(); } step(); close();',
 'b':'step(); step(); step(); have separate(memory(q[i]), memory(q[j])) by { close(); } step(); close();',
 'c':'step(); have r == q by { close(); } step(); step(); have separate(memory(r[i]), memory(q[j])) by { close(); } step(); close();',
 'd':'step(); have r == q by { close(); } step(); have q[i] == 1 by { close(); } step(); step(); close();',
 'e':'step(); step(); step(); have r[i] == 1 by { close(); } step(); close();',
 'f':'step(); have r + i != q + j by { close(); } step(); step(); step(); close();'}.items(): cfd('7627c','T_'+n,I,E%b)

C='void issue(int *pool, int *p) { p[0] = 5; }\nint bad(void) { int a; int x; a = 0; x = 1; issue(&a, &x); return x; }'
P='authorized resource slot(pool: int32*) {}\nauthorized resource other(pool: int32*) {}\n'
HD='//V\nvoid issue(int32* pool, int32* p) { owns authority(slot(pool)); requires defined(count(slot(pool)) + 1); requires count(slot(pool)) == 0; produces slot(pool); %s } by { %s }'
own=lambda nm,args='pool, p':(HD%('ensures p[0] == 5;','fold(%s(%s)); create(slot(pool)); unfold(%s(%s)); step_until(function.exit); close();'%(nm,args,nm,args))).replace('int bad','')
C1=C.split('\n')[0]
def forge(n,res,nm='late',args='pool, p',pre=''): cfd('7628','F_'+n,C1,P+pre+res+'\n'+own(nm,args))
c1='count(slot(pool)) == 1'
forge('plain','resource late(pool: int32*, p: int32*) { if %s { owns p[0..1]; } }'%c1)
forge('pred','resource late(pool: int32*, p: int32*) { if one(pool) { owns p[0..1]; } }',pre='predicate one(pool: int32*) { count(slot(pool)) == 1 }\n')
forge('fun','resource late(pool: int32*, p: int32*) { if one(pool) == 1 { owns p[0..1]; } }',pre='function one(pool: int32*) -> int { count(slot(pool)) }\n')
forge('funb','resource late(pool: int32*, p: int32*) { if one(pool) { owns p[0..1]; } }',pre='function one(pool: int32*) -> Bool { count(slot(pool)) == 1 }\n')
forge('nested','resource in1(pool: int32*, p: int32*) { if %s { owns p[0..1]; } }\nresource late(pool: int32*, p: int32*) { owns in1(pool, p); }'%c1)
forge('auth2','resource late(pool: int32*, p: int32*) { owns authority(other(pool)); if %s { owns p[0..1]; } }'%c1)
forge('oranchor','resource late(pool: int32*, p: int32*) { owns authority(slot(p)); if %s { owns p[0..1]; } }'%c1)
forge('else','resource late(pool: int32*, p: int32*) { if count(slot(pool)) == 0 { } else { owns p[0..1]; } }')
forge('and','resource late(pool: int32*, p: int32*) { if p == p and %s { owns p[0..1]; } }'%c1)
forge('quant','resource late(pool: int32*, p: int32*) { if exists(k: int32) { k == 0 and %s } { owns p[0..1]; } }'%c1)
forge('range','resource late(pool: int32*, p: int32*) { owns p[0..count(slot(pool))]; }')
forge('iter','resource late(pool: int32*, p: int32*) { forall (k: int32) where 0 <= k and k < count(slot(pool)) { owns p[k]; } }')
forge('match','resource late(pool: int32*, p: int32*) { match count(slot(pool)) { 0 => { } _ => { owns p[0..1]; } } }')
forge('fldif','resource late(pool: int32*, p: int32*) { field n: int; fact n == count(slot(pool)); if n == 1 { owns p[0..1]; } }')
# stale fact: seen
S1='void issue(int *pool) { }'
HS='//V\nvoid issue(int32* pool) { owns authority(slot(pool)); requires defined(count(slot(pool)) + 1); requires count(slot(pool)) == 0; produces slot(pool); ensures 0 == 1; } by { step_until(function.exit); %s create(slot(pool)); %s have count(slot(pool)) == 0 by { %s } close(); }'
def stale(n,res,f='fold(seen(pool));',u='unfold(seen(pool));',b='close();',pre=''): cfd('7628','F_s_'+n,S1,P+pre+res+'\n'+HS%(f,u,b))
c0='count(slot(pool)) == 0'
stale('plain','resource seen(pool: int32*) { fact %s; }'%c0)
stale('pred','resource seen(pool: int32*) { fact zero(pool); }',b='unfold(zero(pool)); close();',pre='predicate zero(pool: int32*) { %s }\n'%c0)
stale('fun','resource seen(pool: int32*) { fact zc(pool) == 0; }',b='reveal(zc(pool)); close();',pre='function zc(pool: int32*) -> int { count(slot(pool)) }\n')
stale('fun2','resource seen(pool: int32*) { fact zd(pool) == 0; }',b='reveal(zd(pool)); reveal(zc(pool)); close();',pre='function zc(pool: int32*) -> int { count(slot(pool)) }\nfunction zd(pool: int32*) -> int { zc(pool) }\n')
stale('let','resource seen(pool: int32*) { fact (let n = count(slot(pool)); n == 0); }')
stale('imp','resource seen(pool: int32*) { fact pool == pool implies %s; }'%c0)
stale('child','resource inn(pool: int32*) { fact %s; }\nresource seen(pool: int32*) { owns inn(pool); }'%c0,u='unfold(seen(pool)); unfold(inn(pool));')
stale('otherauth','resource seen(pool: int32*) { owns authority(other(pool)); fact %s; }'%c0)
stale('condauth','resource seen(pool: int32*) { if 1 == 2 { owns authority(slot(pool)); } fact %s; }'%c0)
stale('condauth2','resource seen(pool: int32*, b: int32) { if b == 1 { owns authority(slot(pool)); } fact %s; }'%c0,f='fold(seen(pool, 0));',u='unfold(seen(pool, 0));')
stale('viewauth','resource seen(pool: int32*) { views authority(slot(pool)); fact %s; }'%c0)
stale('field','resource seen(pool: int32*) { field n: int; fact n == count(slot(pool)); }',f='let s = fold(seen(pool), { n: 0 });',u='unfold(s);')
stale('witness','resource seen(pool: int32*) { exists n: int where n == count(slot(pool)); fact n == 0; }')
stale('memq','resource seen(pool: int32*) { fact forall (k: int32) { count(slot(pool)) == 0 }; }')
# callee creates while resource folded
cal='void mk(int *pool) { }\nvoid g(int *pool) { mk(pool); }'
cfd('7628','F_callee',cal,P+'resource seen(pool: int32*) { fact %s; }\n//V\nvoid mk(int32* pool) { owns authority(slot(pool)); requires defined(count(slot(pool)) + 1); requires %s; produces slot(pool); ensures count(slot(pool)) == 1; } by { create(slot(pool)); step_until(function.exit); close(); }\nvoid g(int32* pool) { owns authority(slot(pool)); requires defined(count(slot(pool)) + 1); requires %s; owns seen(pool); produces slot(pool); ensures 0 == 1; } by { step(); unfold(seen(pool)); have 0 == 1 by { close(); } fold(seen(pool)); step_until(function.exit); close(); }'%(c0,c0,c0))
# true controls
def ok(n,res,f,u,b='close();',pre='',ens='0 == 0'): cfd('7628','T_'+n,S1,P+pre+res+'\n//V\nvoid issue(int32* pool) { owns authority(slot(pool)); requires %s; ensures %s; } by { %s %s have %s by { %s } step_until(function.exit); close(); }'%(c0,ens,f,u,c0,b))
O='owns authority(slot(pool)); '
ok('plain','resource seen(pool: int32*) { %sfact %s; }'%(O,c0),'fold(seen(pool));','unfold(seen(pool));')
ok('field','resource seen(pool: int32*) { field n: int; %sfact count(slot(pool)) == n; }'%O,'let s = fold(seen(pool), { n: 0 });','unfold(s);')
ok('fieldrev','resource seen(pool: int32*) { field n: int; fact count(slot(pool)) == n; %s }'%O,'let s = fold(seen(pool), { n: 0 });','unfold(s);')
ok('pred','resource seen(pool: int32*) { %sfact zero(pool); }'%O,'have zero(pool) by { unfold(zero(pool)); close(); } fold(seen(pool));','unfold(seen(pool));','unfold(zero(pool)); close();','predicate zero(pool: int32*) { %s }\n'%c0)
ok('cond','resource seen(pool: int32*, b: int32) { %sif b == 0 { fact %s; } }'%(O,c0),'fold(seen(pool, 0));','unfold(seen(pool, 0));')
ok('imp','resource seen(pool: int32*, b: int32) { %sfact b == 0 implies %s; }'%(O,c0),'fold(seen(pool, 0));','unfold(seen(pool, 0));')
ok('both','resource seen(pool: int32*, b: int32) { if b == 0 { %sfact %s; } }'%(O,c0),'fold(seen(pool, 0));','unfold(seen(pool, 0));')
ok('child','resource seen(pool: int32*) { %sfact %s; }\nresource outr(pool: int32*) { owns seen(pool); }'%(O,c0),'fold(seen(pool)); fold(outr(pool));','unfold(outr(pool)); unfold(seen(pool));')
