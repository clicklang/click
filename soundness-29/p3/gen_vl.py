exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_vw.py').read().split("RD='int rd")[0].replace("O='b16v'","O='b16w'"))
F='void put(int **z) { %s }\n'
R='int run(int **z) { put(z); clobber(); return **z; }\n'
CL='int clobber(void) { int a[64]; for (int i = 0; i < 64; i++) a[i] = 9; return a[3]; }\n'
P='void put(int32** z) { %s produces slot(z);%s } by { %s step_until(function.exit); close(); }\n'
def full(n,body,pf,k='F',con='consumes *z;',ens=' ensures **z == 3;'):
    z(n,k,F%body+'void clobber(void);\n'+R,P%(con,ens,pf)+'extern void clobber() { ensures 1 == 1; }\nint32 run(int32** z) { consumes *z; ensures result == 3; } by { step(); step(); unfold(slot(z)); step(); close(); }\n')
full('cl','const int x = 3; *z = (int *)&x;','step(); step(); fold(slot(z));'); full('cl0','const int x = 3; *z = (int *)&x;','step(); step(); fold(slot(z));',ens=''); full('nc','int x = 3; *z = &x;','step(); step(); fold(slot(z));'); full('blk','{ const int x = 3; *z = (int *)&x; }','step(); step(); fold(slot(z));'); full('arr','const int x[2] = {3, 4}; *z = (int *)x;','step(); step(); fold(slot(z));'); full('arrs','const int x[2] = {3, 4}; *z = (int *)&x[0];','step_until(function.exit); fold(slot(z));'); full('st','static const int x = 3; *z = (int *)&x;','step(); fold(slot(z));','T')
full('cp','const int x = 3; const int *t = &x; *z = (int *)t;','step(); step(); step(); fold(slot(z));')
z('uarray','F','int f(int **z, int n) { const int x = n; *z = (int *)&x; return 0; }\nint run(int **z) { f(z, 5); return **z; }\n','int32 f(int32** z, int32 n) { consumes *z; produces slot(z); ensures result == 0; ensures **z == n; } by { step(); step(); fold(slot(z)); step_until(function.exit); close(); }\nint32 run(int32** z) { consumes *z; ensures result == 5; } by { step(); unfold(slot(z)); step(); close(); }\n')
z('loop','F','int run(int **z) { int i = 0; while (i < 1) { const int x = 3; *z = (int *)&x; i = i + 1; } return **z; }\n','int32 run(int32** z) { consumes *z; ensures 1 == 1; } by { step(); loop { owns *z; decreases 1 - i; invariant 0 <= i and i <= 1; invariant i == 1 implies **z == 3; maintain by { step_until(end); close(); } } step(); close(); }\n')
