exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_vw.py').read().split("RD='int rd")[0].replace("O='b16v'","O='b16x'"))
def full(n,body,steps,k='F',ens='',tail='step_until(function.exit); close();',res='result == 3'):
    C='int put(int **z) { %s return 0; }\nvoid clobber(void);\nint run(int **z) { put(z); clobber(); return **z; }\n'%body
    z(n,k,C,'int32 put(int32** z) { owns slot(z);%s } by { %s %s }\nextern void clobber() { ensures 1 == 1; }\nint32 run(int32** z) { owns slot(z); ensures %s; } by { step(); step(); unfold(slot(z)); step(); fold(slot(z)); close(); }\n'%(ens,steps,tail,res))
A='unfold(slot(z)); step(); fold(slot(z));'
for e,nm,r in (('','','1 == 1'),(' ensures **z == 3;','_v','result == 3')):
    full('cl'+nm,'const int x = 3; *z = (int *)&x;','step(); step(); '+A,ens=e,res=r)
    full('cl2'+nm,'const int x = 3; *z = (int *)&x;','step(); step(); '+A,ens=e,res=r,tail='step(); close();')
    full('clu'+nm,'const int x = 3; *z = (int *)&x;','step(); '+A,ens=e,res=r)
    full('arr'+nm,'const int x[2] = {3, 4}; *z = (int *)x;','step(); step(); '+A,ens=e,res=r)
    full('bl'+nm,'{ const int x = 3; *z = (int *)&x; }','step(); step(); '+A,ens=e,res=r)
    full('nc'+nm,'int x = 3; *z = &x;','step(); step(); '+A,ens=e,res=r)
    full('sc'+nm,'static const int x = 3; *z = (int *)&x;','step(); '+A,ens=e,res=r,k='T'); full('sc2'+nm,'static const int x = 3; *z = (int *)&x;','step(); step(); '+A,ens=e,res=r,k='T')
z('one','F','int run(int **z) { { const int x = 3; *z = (int *)&x; } return **z; }\n','int32 run(int32** z) { owns slot(z); ensures 1 == 1; } by { step(); step(); unfold(slot(z)); step(); fold(slot(z)); step(); unfold(slot(z)); step(); fold(slot(z)); close(); }\n')
z('one2','F','int run(int **z) { int i = 0; while (i < 1) { const int x = 3; *z = (int *)&x; i = i + 1; } return **z; }\n','int32 run(int32** z) { owns slot(z); } by { step(); step(); loop { owns slot(z); invariant 0 <= i and i <= 1; decreases 1 - i; maintain by { step(); step(); unfold(slot(z)); step(); fold(slot(z)); step(); close(); } } unfold(slot(z)); step(); fold(slot(z)); close(); }\n')
