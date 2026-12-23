C='int f(void) { int i = 0; int m = 3; int j = 0; while (i < 2) { j = 0; while (j < m) { j = j + 1; } m = 1; i = i + 1; } return j; }'
IN='loop { decreases m - j; invariant 0 <= j and j <= m; invariant j == iterations; }'
for n in (2,3,4,5,6):
    T(f'n{n}',C,'int32 f() { ensures @; } by { step_until(loop(1).entry); '+IN+' '+'step(); '*n+IN+' step_until(function.exit); close(); }',[('T1','result == 1')])
C2='int f(int c) { int j = 0; int r = 0; if (c) { while (j < 3) { j = j + 1; } } else { r = 1; } return j; }'
for n in (3,4): T(f'b{n}',C2,'int32 f(int32 c) { ensures @; } by { '+'step(); '*n+'branch { true => { loop { decreases 3 - j; invariant 0 <= j and j <= 3; invariant j == iterations; } } false => { step(); } } step_until(function.exit); close(); }',[('T3','result == 3 or result == 0')])
