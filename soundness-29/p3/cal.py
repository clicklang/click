exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
CB='int g[4];\nvoid set(int* x) { *x = 99; }\n'
KB='void set(int32* x) { owns x[0..1]; ensures *x == 99; }\nint32 f(int32 c, int32 d, int32 i, int32 j) { requires 0 <= i and i < 3; requires 0 <= j and j < 3; owns g[0..4]; ensures 0 == 0; } by { %s }'
for n in range(1,7):
    cfd('cal','T_a%d'%n,CB+'int f(int c, int d, int i, int j) { int* p = &g[i]; int* q = &g[j]; if (c > 0) { g[2] = 9; } else { p[0] = 2; } return p[1]; }',KB%('step(); '*n+'branch { true => { step(); } false => { step(); } } step(); close();'))
    cfd('cal','T_b%d'%n,CB+'int f(int c, int d, int i, int j) { int* p; int* q; p = &g[i]; q = &g[j]; if (c > 0) { if (d > 0) { set(&g[i + 1]); } g[2] = 9; } else { p[0] = 2; q[1] = 3; } g[1] = 4; return p[1]; }',KB%('step(); '*n+'branch { true => { branch { true => { step(); } false => { } } step(); } false => { step(); step(); } } step(); step(); close();'))
