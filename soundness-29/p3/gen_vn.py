exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_vw.py').read().split("RD='int rd")[0].replace("O='b16v'","O='b16y'"))
X='const int x = 3; *z = (int *)&x;'
for nm,dc,k in (('c',X,'F'),('n','int x = 3; *z = &x;','F'),('a','const int x[2] = {3, 4}; *z = (int *)x;','F'),('b','{ const int x = 3; *z = (int *)&x; }','F')):
  for i,pre in enumerate(['','step(); ','step(); step(); ']):
    C='int put(int **z) { %s return 0; }\nvoid clobber(void);\nint run(int **z) { put(z); clobber(); return **z; }\n'%dc
    z('%s%d'%(nm,i),k,C,'int32 put(int32** z) { owns slot(z); } by { %sunfold(slot(z)); step(); fold(slot(z)); step_until(function.exit); close(); }\nextern void clobber() { ensures 1 == 1; }\nint32 run(int32** z) { owns slot(z); } by { step(); step(); step(); unfold(slot(z)); step(); fold(slot(z)); close(); }\n'%pre)
    # local in the same function, scope
    z('%s%ds'%(nm,i),k,'int run(int **z) { int r = 0; { %s } r = **z; return r; }\n'%dc.replace('{ const int x = 3; *z = (int *)&x; }',X),'int32 run(int32** z) { owns slot(z); } by { step(); %sunfold(slot(z)); step(); fold(slot(z)); unfold(slot(z)); step(); fold(slot(z)); step_until(function.exit); close(); }\n'%pre)
