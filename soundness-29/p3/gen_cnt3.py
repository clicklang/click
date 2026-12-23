exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_cnt2.py').read().split("F='fact count")[0].replace("'7628b'","'7628c'"))
D='7628c'
def memf(n,body,setup,by,c='void issue(int **pp, int *a, int *b) { *pp = b; }',ens='0 == 1'):
    cfd(D,n,c,P+body+'\n//V\nvoid issue(int32** pp, int32* a, int32* b) { %s ensures %s; } by { %s }'%(setup,ens,by))
A='owns pp[0..1]; owns authority(slot(a)); owns authority(slot(b)); requires *pp == a; requires count(slot(a)) == 0; requires count(slot(b)) == 1;'
memf('F_own','resource seen(pp: int32**) { field n: int32; owns pp[0..1]; owns authority(slot(*pp)); fact count(slot(*pp)) == n; }',A,'let s = fold(seen(pp), { n: 0 }); step(); unfold(s); have count(slot(b)) == 0 by { close(); } step_until(function.exit); close();')
memf('F_view','resource seen(pp: int32**) { field n: int32; views pp[0..1]; owns authority(slot(*pp)); fact count(slot(*pp)) == n; }',A,'let s = fold(seen(pp), { n: 0 }); step(); unfold(s); have count(slot(b)) == 0 by { close(); } step_until(function.exit); close();')
memf('F_pair','resource seen(a: int32*, b: int32*) { field n: int32; owns authority(slot(a)); fact a == b implies count(slot(b)) == n; }',A,'let s = fold(seen(a, b), { n: 0 }); unfold(s); step_until(function.exit); close();')
memf('T_own','resource seen(pp: int32**) { field n: int32; owns pp[0..1]; owns authority(slot(*pp)); fact count(slot(*pp)) == n; }',A,'step(); let s = fold(seen(pp), { n: 1 }); unfold(s); have count(slot(b)) == 1 by { close(); } close();',ens='*pp == b')
S1='void issue(int *pool) { }'
cfd(D,'F_funr',S1,P+'function zc(pool: int32*) -> int { count(slot(pool)) }\nresource seen(pool: int32*) { field n: int32; fact zc(pool) == n; }\n//V\nvoid issue(int32* pool) { owns authority(slot(pool)); requires defined(count(slot(pool)) + 1); requires count(slot(pool)) == 0; produces slot(pool); ensures 0 == 1; } by { step_until(function.exit); have zc(pool) == 0 by { reveal(zc(pool)); close(); } let s = fold(seen(pool), { n: 0 }); create(slot(pool)); unfold(s); have count(slot(pool)) == 0 by { reveal(zc(pool)); close(); } close(); }')
