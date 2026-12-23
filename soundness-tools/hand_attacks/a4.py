# outer stepped twice; inner runs i=1: 3 passes, i=2: 1 pass (m = 3 then 1)
C='int f(void) { int i = 0; int m = 3; int j = 0; while (i < 2) { j = 0; while (j < m) { j = j + 1; } m = 1; i = i + 1; } return j; }'
IN='loop { decreases m - j; invariant 0 <= j and j <= m; invariant j == iterations; }'
def P(mid,end): return 'int32 f() { ensures @; } by { step_until(loop(1).entry); '+IN+' '+mid+' step_until(loop(1).entry); '+IN+' '+end+' step_until(function.exit); close(); }'
T('base',C,P('',''),[('T1','result == 1'),('F3','result == 3')])
for k,(m,e) in enumerate([('have loop(1).iterations == 3;',''),('','have loop(1).iterations == 1;'),('','have loop(1).iterations == 3;'),('have loop(1).iterations == 3;','have loop(1).iterations == 3;'),('have at(loop(1).head, j) == 3;','have at(loop(1).head, j) == 3;'),('have at(loop(1).head, m) == 3;','have at(loop(1).head, m) == 1;'),('have at(loop(1).entry, m) == 3;','have at(loop(1).entry, m) == 3;'),('have at(loop(1).exit, j) == 3;','have at(loop(1).exit, j) == 3;'),('have at(statement(5).entry, m) == 3;','have at(statement(5).entry, m) == 3;'),('','have at(loop(1).exit, m) == 3;')]):
    T(f'v{k}',C,P(m,e),[('T1','result == 1'),('F3','result == 3')])
# facts named by a point, then the point is revisited
for k,(m,e) in enumerate([('have at(loop(1).exit, j) == 3;','have false by { rewrite(at(loop(1).exit, j), j); close(); }'),('have loop(1).iterations == 3;','have false;'),('have at(loop(1).head, j) == 3;','have at(loop(1).head, j) == j; have j == 3; have false;'),('have at(loop(1).exit, j) == 3;','have at(loop(1).exit, j) == j; have j == 3; have false;'),('have at(loop(1).entry, m) == 3;','have at(loop(1).entry, m) == m; have false;')]):
    T(f'z{k}',C,P(m,e),[('F3','result == 3')])
# one arm only
C2='int f(int c) { int j = 0; int r = 0; if (c) { while (j < 3) { j = j + 1; } } else { r = 1; } return j; }'
L2='loop { decreases 3 - j; invariant 0 <= j and j <= 3; invariant j == iterations; }'
T('arm',C2,'int32 f(int32 c) { ensures @; } by { step(); step(); branch { true => { step_until(loop(0).entry); '+L2+' } false => { step(); } } have loop(0).iterations == 3; step_until(function.exit); close(); }',[('F3','result == 3')])
T('arm2',C2,'int32 f(int32 c) { ensures @; } by { step(); step(); branch { true => { step_until(loop(0).entry); '+L2+' } false => { step(); } } have at(loop(0).exit, j) == 3; step_until(function.exit); close(); }',[('F3','result == 3')])
# do loop and break counts
T('do','int f(void) { int i = 0; do { i = i + 1; } while (i < 3); return i; }','int32 f() { ensures @; } by { step_until(loop(0).entry); loop { decreases 3 - i; invariant 0 <= i and i <= 2; invariant i == iterations; } have loop(0).iterations == 2; have loop(0).iterations == 3; step_until(function.exit); close(); }',[('F2','result == 2')])
T('do2','int f(void) { int i = 0; do { i = i + 1; } while (i < 3); return i; }','int32 f() { ensures @; } by { step_until(loop(0).entry); loop { decreases 3 - i; invariant 0 <= i and i <= 2; invariant i == iterations; } have loop(0).iterations == 2; step_until(function.exit); close(); }',[('F2','result == 2'),('T3','result == 3')])
T('dec','int f(void) { int i = 0; while (1) { i = 1; } return i; }','int32 f() { ensures @; } by { step_until(loop(0).entry); loop { decreases 5 - iterations; invariant iterations <= 5; } step_until(function.exit); close(); }',[('F2','result == 2')])
