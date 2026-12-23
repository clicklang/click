exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_vw.py').read().split("RD='int rd")[0].replace("O='b16v'","O='b16u'"))
for nm,dc,ty in (('c','const int x = 3; *z = (int *)&x;','F'),('n','int x = 3; *z = &x;','F'),('a','const int x[2] = {3, 4}; *z = (int *)x;','F')):
  for i in range(1,5):
   for j in range(0,4):
    z('in_%s%d%d'%(nm,i,j),'F','int run(int **z) { int r = 0; { %s } r = **z; return r; }\n'%dc,'int32 run(int32** z) { owns slot(z); } by { %s unfold(slot(z)); step(); fold(slot(z)); %s unfold(slot(z)); step(); fold(slot(z)); step_until(function.exit); close(); }\n'%('step(); '*i,'step(); '*j))
LO='int run(int **z) { int i = 0; int r = 0; while (i < 2) { if (i == 1) { r = **z; } const int x = i + 3; *z = (int *)&x; i = i + 1; } return r; }\n'
