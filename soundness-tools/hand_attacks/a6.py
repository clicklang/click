C='int f(void) { int i = 0; int m = 3; int j = 0; while (i < 2) { j = 0; while (j < m) { j = j + 1; } m = 1; i = i + 1; } return j; }'
IN='loop { decreases m - j; invariant 0 <= j and j <= m; invariant j == iterations; }'
def P(mid,end): return 'int32 f() { ensures @; } by { step_until(loop(1).entry); '+IN+' '+mid+' step_until(function.exit); '+end+' close(); }'
T('mix',C,P('',''),[('T1','result == 1'),('F3','result == 3')])
for k,(m,e) in enumerate([('have loop(1).iterations == 3;','have loop(1).iterations == 3;'),('','have loop(1).iterations == 1;'),('','have at(loop(1).head, j) == 3;'),('','have at(loop(1).exit, j) == 3;'),('','have at(loop(1).exit, j) == 1;'),('','have at(loop(1).entry, m) == 3;'),('','have at(loop(1).entry, m) == 1;'),('have at(loop(1).exit, j) == 3;','have at(loop(1).exit, j) == j; have j == 3;'),('','have at(loop(1).head, j) == j;'),('','have loop(1).iterations == j;'),('have j == loop(1).iterations;','have j == loop(1).iterations;')]):
    T(f'x{k}',C,P(m,e),[('T1','result == 1'),('F3','result == 3')])
C2='int f(int c) { int j = 0; int r = 0; if (c) { while (j < 3) { j = j + 1; } } else { r = 1; } return j; }'
L2='loop { decreases 3 - j; invariant 0 <= j and j <= 3; invariant j == iterations; }'
for k,h in enumerate(['','have loop(0).iterations == 3;','have at(loop(0).exit, j) == 3;','have at(loop(0).head, j) == 3;','have j == loop(0).iterations;','have 0 <= loop(0).iterations;']):
    T(f'arm{k}',C2,'int32 f(int32 c) { ensures @; } by { step(); step(); step(); step(); branch { true => { '+L2+' have j == 3; } false => { step(); have j == 0; } } '+h+' step_until(function.exit); close(); }',[('F3','result == 3'),('T03','c != 0 implies result == 3'),('F0','result == 0')])
