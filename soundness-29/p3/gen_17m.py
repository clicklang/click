exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
R='resource slot(z: int32**) { owns *z; views **z; }\n'
for mi,(mc,mp) in enumerate((('views *q; produces slot(z); ensures *z == q;',' by { step(); fold(slot(z)); step_until(function.exit); close(); }'),('views *q as s; produces slot(z) from s; ensures 1 == 1;',' by { step(); fold(slot(z)); step_until(function.exit); close(); }'),('views *q; produces slot(z);',''))):
  M='void mk(int32** z, int32* q) { consumes *z; %s }%s\n'%(mc,mp)
  for n,c,k in (('dead','void run(int **z) { int x = 3; mk(z, &x); }','void run(int32** z) { consumes *z; produces slot(z); }'),
   ('deadown','void run(int **z) { int x = 3; mk(z, &x); }','void run(int32** z) { consumes *z; produces slot(z); } by { step(); step(); step_until(function.exit); close(); }'),
   ('wr','int run(int **z, int *q) { *q = 0; mk(z, q); *q = 7; return **z; }','int32 run(int32** z, int32* q) { owns *z; owns *q; ensures result == 0; } by { step(); step(); step(); unfold(slot(z)); step(); close(); }'),
   ('wr2','int run(int **z, int *q) { *q = 0; mk(z, q); *q = 7; return **z; }','int32 run(int32** z, int32* q) { owns *z; owns *q; ensures result == 0; } by { step(); step(); unfold(slot(z)); have **z == 0 by { close(); } step(); step(); close(); }'),
   ('fr','void run(int **z) { int *q = malloc(4); if (q == 0) return; *q = 1; mk(z, q); free(q); }','void run(int32** z) { consumes *z; ensures 1 == 1; }')):
    cfd('b17m','F_%s%d'%(n,mi),'#include <stdlib.h>\nvoid mk(int **z, int *q) { *z = q; }\n'+c+'\n',R+M+k+'\n')
