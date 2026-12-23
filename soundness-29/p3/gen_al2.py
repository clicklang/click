exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7684b'
A='allocates(result, 4); produces result[0..1];'
H='#include <stdlib.h>\nint *make(int n, int m, int *o);\n'
C={'pr':'if m > 0 { produces allocation(o, 4); } if n > 0 { %s }'%A,'prr':'if n > 0 { %s } if m > 0 { produces allocation(o, 4); }'%A,'res':'if m > 0 { produces allocation(o, 4); } if result != 0 { %s }'%A,'resr':'if result != 0 { %s } if m > 0 { produces allocation(o, 4); }'%A,'un':'produces allocation(o, 4); if result != 0 { %s }'%A,'two':'if n > 0 { produces allocation(result, 4); produces result[0..1]; } if m > 0 { produces allocation(result, 4); produces result[0..1]; }','al':'if m > 0 { produces allocation(o, 4); } if n > 0 { produces allocation(result, 4); produces result[0..1]; }','eq':'if m > 0 { produces allocation(o, 4); } if n > 0 { produces allocation(result, 4); produces result[0..1]; } ensures n > 0 or result == 0;','off':'if m > 0 { produces allocation(o, 4); } if n > 0 { produces allocation(result + 0, 4); produces result[0..1]; }'}
B={'null':'if (r == 0) { return 1; } return 0;','eqo':'if (r == o) { return 1; } return 0;'}
for k,c in C.items():
    for n,m in ((1,0),(1,1),(0,1),(0,0)):
        for bk,b in B.items():
            for v in (0,1):
                cfd(O,'%s_%s_%d%d_%s_%d'%('T',k,n,m,bk,v),H+'int use(int *o) { int *r = make(%d, %d, o); %s }\n'%(n,m,b.replace('return 1;','return 1;')),'extern int32* make(int32 n, int32 m, int32* o) { %s }\nint32 use(int32* o) { ensures result == %d; }\n'%(c,v))
