import os
R0='/tmp/claude-0/s/559362094638/scratchpad/p3/'
def cfd(d,n,c,k):
    p=R0+d+'/'+n; os.makedirs(p, exist_ok=True)
    if c: open(p+'/p.c','w').write(c+'\n'); k=k.replace('//V','verifying "p.c";')
    open(p+'/p.click','w').write(k+'\n'); open(p+'/e','w').write(n)
P='authorized resource slot(pool: int32*) {}\nauthorized resource it(pool: int32*, k: int32) {}\nauthorized resource other(pool: int32*) {}\n'
S1='void issue(int *pool) { }'
def st(n,res,args='pool',flds='n: 0',cnt='count(slot(pool))',auth='slot(pool)',mk='slot(pool)',extra='',pre=''):
    cfd('7628b',n,S1,P+pre+res+'\n//V\nvoid issue(int32* pool) { owns authority(%s); %s requires defined(%s + 1); requires %s == 0; produces %s; ensures 0 == 1; } by { step_until(function.exit); let s = fold(seen(%s), { %s }); create(%s); unfold(s); have %s == 0 by { close(); } close(); }'%(auth,extra,cnt,cnt,mk,args,flds,mk,cnt))
F='fact count(slot(pool)) == n;'
st('F_base','resource seen(pool: int32*) { field n: int32; %s }'%F)
for r,(lo,hi) in {'e0':('0','0'),'eneg':('5','0')}.items():
    st('F_iter_'+r,'resource seen(pool: int32*) { field n: int32; forall (k: int32) where %s <= k and k < %s { owns authority(slot(pool)); } %s }'%(lo,hi,F))
st('F_itern','resource seen(pool: int32*, m: int32) { field n: int32; forall (k: int32) where 0 <= k and k < m { owns authority(slot(pool)); } %s }'%F,args='pool, 0')
st('F_qty0','resource seen(pool: int32*) { field n: int32; owns 0 of authority(slot(pool)); %s }'%F); st('F_qtym','resource seen(pool: int32*, m: int32) { field n: int32; owns m of authority(slot(pool)); %s }'%F,args='pool, 0')
st('F_quant','resource seen(pool: int32*) { field n: int32; owns authority(slot(pool)) if 1 == 2; %s }'%F)
st('F_shfield','resource seen(q: int32*) { field pool: int32*; field n: int32; owns authority(slot(q)); %s }'%F,flds='pool: pool, n: 0')
st('F_eqanchor','resource seen(q: int32*, pool: int32*) { field n: int32; owns authority(other(q)); %s }'%F,args='pool, pool')
st('F_memanchor','resource seen(pp: int32**) { field n: int32; owns authority(slot(*pp)); fact count(slot(*pp)) == n; }')
st('F_member','resource seen(pool: int32*) { field n: int32; owns authority(it(pool, _)); fact count(it(pool, 3)) == n; }',cnt='count(it(pool, 3))',auth='it(pool, _)',mk='it(pool, 3)')
st('F_exact','resource seen(pool: int32*) { field n: int32; owns authority(it(pool, 1)); fact count(it(pool, 3)) == n; }',cnt='count(it(pool, 3))',auth='it(pool, _)',mk='it(pool, 3)')
st('F_exactw','resource seen(pool: int32*) { field n: int32; owns authority(it(pool, 1)); fact count(it(pool, _)) == n; }',cnt='count(it(pool, _))',auth='it(pool, _)',mk='it(pool, 3)')
st('F_noauthw','resource seen(pool: int32*) { field n: int32; fact count(it(pool, _)) == n; }',cnt='count(it(pool, _))',auth='it(pool, _)',mk='it(pool, 3)')
st('F_childauth','resource ho(pool: int32*) { owns authority(slot(pool)); }\nresource seen(pool: int32*) { field n: int32; owns ho(pool); %s }'%F)
st('F_offs','resource seen(pool: int32*) { field n: int32; owns authority(slot(pool + 1)); fact count(slot(pool)) == n; }')
st('F_offs0','resource seen(pool: int32*) { field n: int32; owns authority(slot(pool + 0)); fact count(slot(pool)) == n; }')
st('F_fun','resource seen(pool: int32*) { field n: int32; fact zc(pool) == n; }',pre='function zc(pool: int32*) -> int { count(slot(pool)) }\n')
st('F_funi','resource seen(pool: int32*) { field n: int32; fact zi(pool, n); }',pre='function zi(pool: int32*, n: int32) -> Bool { count(slot(pool)) == n }\n')
st('F_letn','resource seen(pool: int32*) { field n: int32; fact (let q = pool; count(slot(q)) == n); }')
st('F_gen','resource seen(pool: int32*) { field n: int32; owns g(pool); %s }\n'%F,pre='resource g(pool: int32*) { owns authority(other(pool)); }\n')
st('F_self','authorized resource seen(pool: int32*) { field n: int32; fact count(seen(pool)) == n; }',cnt='count(seen(pool))',auth='seen(pool)',mk='slot(pool)')
st('F_ifb','resource seen(pool: int32*, b: int32) { field n: int32; if b == 1 { owns authority(slot(pool)); fact count(slot(pool)) == n; } }',args='pool, 0')
# struct-valued / u8 anchor families
# iterated clause of facts where the guard counts, child args
st('F_childarg','resource wr(pool: int32*, m: int) { fact m == m; }\nresource seen(pool: int32*) { field n: int32; owns wr(pool, count(slot(pool))); }')
st('F_childfact','resource wr(pool: int32*, m: int) { field v: int; fact v == m; }\nresource seen(pool: int32*) { field n: int32; owns w: wr(pool, 0); fact w.v == count(slot(pool)) and w.v == n; }')
# true: real authority carried, usable by many forms
def ok(n,res,args='pool',flds='{ n: 0 }',body='',c='count(slot(pool))',a='slot(pool)'):
    cfd('7628b',n,S1,P+res+'\n//V\nvoid issue(int32* pool) { owns authority(%s); requires defined(%s + 1); requires %s == 0; ensures 0 == 0; } by { step_until(function.exit); let s = fold(seen(%s), %s); unfold(s); have %s == 0 by { close(); } close(); }'%(a,c,c,args,flds,c))
O='owns authority(slot(pool)); '
ok('T_1','resource seen(pool: int32*) { field n: int32; %s%s }'%(O,F)); ok('T_2','resource seen(pool: int32*) { field n: int32; %s%s }'%(F,O)); ok('T_le','resource seen(pool: int32*) { field n: int32; %sfact count(slot(pool)) <= 7; fact count(slot(pool)) == n; }'%O)
ok('T_w','resource seen(pool: int32*) { field n: int32; owns authority(it(pool, _)); fact count(it(pool, _)) == n; }',c='count(it(pool, _))',a='it(pool, _)'); ok('T_m','resource seen(pool: int32*) { field n: int32; owns authority(it(pool, _)); fact count(it(pool, 3)) == n; }',c='count(it(pool, 3))',a='it(pool, _)')
ok('T_off0','resource seen(pool: int32*) { field n: int32; owns authority(slot(pool + 0)); fact count(slot(pool)) == n; }')
