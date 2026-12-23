exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_cnt2.py').read().split("F='fact count")[0].replace("'7628b'","'7628e'"))
D='7628e'; S1='void issue(int *pool) { }'
Z='function zc(pool: int32*) -> int { count(slot(pool)) }\n'
R='owns authority(slot(pool)); requires defined(count(slot(pool)) + 1); requires count(slot(pool)) == 0; produces slot(pool);'
cfd(D,'F_nores',S1,P+Z+'//V\nvoid issue(int32* pool) { %s ensures 0 == 1; } by { step_until(function.exit); have zc(pool) == 0 by { reveal(zc(pool)); close(); } create(slot(pool)); have count(slot(pool)) == 0 by { reveal(zc(pool)); close(); } close(); }'%R)
cfd(D,'F_noresk',S1,P+Z+'//V\nvoid issue(int32* pool) { %s ensures 0 == 1; } by { step_until(function.exit); have zc(pool) == 0 by { reveal(zc(pool)); close(); } create(slot(pool)); have zc(pool) == 0 by { close(); } have count(slot(pool)) == 0 by { reveal(zc(pool)); close(); } close(); }'%R)
W='void issue(int *pool) { }\nint run(void) { int a = 0; issue(&a); return 1; }'
run='int32 run() { ensures result == 2; } by { step(); step(); create(authority(slot(&a))); step(); destroy(slot(&a)); destroy(authority(slot(&a))); step_until(function.exit); close(); }'
BR='step_until(function.exit); have zc(pool) == 0 by { reveal(zc(pool)); close(); } let s = fold(seen(pool), { n: 0 }); create(slot(pool)); unfold(s); have count(slot(pool)) == 0 by { reveal(zc(pool)); close(); } close();'
RS='resource seen(pool: int32*) { field n: int32; fact zc(pool) == n; }\n'
R2='requires count(slot(pool)) == 0; owns authority(slot(pool)); produces slot(pool);'
cfd(D,'F_run',W,P+Z+RS+'//V\nvoid issue(int32* pool) { %s ensures 0 == 1; } by { %s }\n%s'%(R2,BR,run))
cfd(D,'F_run0',W,P+Z+'//V\nvoid issue(int32* pool) { %s ensures 0 == 1; } by { step_until(function.exit); have zc(pool) == 0 by { reveal(zc(pool)); close(); } create(slot(pool)); have count(slot(pool)) == 0 by { reveal(zc(pool)); close(); } close(); }\n%s'%(R2,run))
cfd(D,'T_run',W,P+Z+RS+'//V\nvoid issue(int32* pool) { %s ensures 0 == 0; } by { step_until(function.exit); create(slot(pool)); close(); }\n%s'%(R2,run.replace('== 2','== 1')))
