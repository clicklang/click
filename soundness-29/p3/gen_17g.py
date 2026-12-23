exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
C='void mk(int *len, int **z) { int x = 3; *len = 0; *z = &x; *len = 1; }\nvoid clobber(void);\nint run(int *len, int **z) { mk(len, z); clobber(); return **z; }\n'
for n,b,o in (('ext','owns *z; views (*z)[0..*len];','owns *len;'),('own','owns *len; owns *z; views (*z)[0..*len];','')):
  for i,m in enumerate(('step(); step(); step(); fold(pre(len, z)); step(); step_until(function.exit); close();','step(); step(); step(); have *len == 0 by { close(); } fold(pre(len, z)); step(); step_until(function.exit); close();')):
    for j,ens in enumerate(('ensures *len == 1;','ensures *len == 1; ensures 1 == 1;')):
      s='resource pre(len: int32*, z: int32**) { %s }\nextern void clobber() { ensures 1 == 1; }\n'%b
      s+='void mk(int32* len, int32** z) { consumes *z; %s produces pre(len, z); %s } by { %s }\n'%(o or 'consumes *len;',ens if o else 'ensures 1 == 1;',m)
      s+='int32 run(int32* len, int32** z) { consumes *z; %s ensures 1 == 1; } by { step(); step(); unfold(pre(len, z)); step(); close(); }\n'%(o or 'consumes *len;')
      cfd('b17g','F_%s%d%d'%(n,i,j),C,s)
