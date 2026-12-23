exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_bw3.py').read().split("def loop(")[0].replace("7655c","7655e"))
I='#include <stdlib.h>\n'
def g(nm,res,body,by,own='consumes *y; consumes allocation(y, 4);',ens='',sig='int *y',ks='int32* y'):
    cfd(O,nm,I+'int run(%s) { %s }'%(sig,body),res+'int32 run(%s) { %s %s } by { %s }'%(ks,own,ens,by))
RD='resource rd(q: int32*) { views *q; }\n'; R42='resource rd(q: int32*) { views *q; fact *q == 42; }\n'
OW='resource an(q: int32*) { owns *q; fact *q == 42; }\nresource rd(q: int32*) { views an(q); }\n'
g('F_free1',RD,'*y = 42; free(y); return *y;','step(); fold(rd(y)); step(); unfold(rd(y)); step(); close();')
g('F_free0',RD,'*y = 42; free(y); return *y;','step(); step(); step(); close();')
g('F_free2',RD,'*y = 42; free(y); return *y;','step(); fold(rd(y)); step(); observe(rd(y)); step(); close();')
g('F_wr',R42,'*y = 42; *y = 7; return *y;','step(); fold(rd(y)); step(); unfold(rd(y)); step(); close();',ens='ensures result == 42;',own='consumes *y;')
g('F_wrown',R42,'*y = 42; *y = 7; return *y;','step(); fold(rd(y)); step(); unfold(rd(y)); step(); close();',ens='ensures result == 42;',own='owns *y;')
g('F_wra',OW,'*y = 42; *y = 7; return *y;','step(); fold(an(y)); fold(rd(y)); unfold(an(y)); step(); unfold(rd(y)); observe(an(y)); step(); close();',ens='ensures result == 42;',own='consumes *y;')
g('F_wrf',R42,'*y = 42; *y = 7; return *y;','step(); fold(rd(y)); step(); have *y == 42 by { unfold(rd(y)); close(); } step(); close();',ens='ensures result == 42;',own='consumes *y;')
g('F_contra',R42,'*y = 42; *y = 7; return *y;','step(); fold(rd(y)); step(); unfold(rd(y)); have 7 == 42 by { close(); } step(); close();',ens='ensures 0 == 1;',own='consumes *y;')
g('T_ok',R42,'*y = 42; return *y;','step(); fold(rd(y)); unfold(rd(y)); step(); close();',ens='ensures result == 42;',own='consumes *y;')
for f,a in (('two','int *y, int *z'),): 
    g('F_call',RD+'int32 get(int32* q) { consumes rd(q); } by { unfold(rd(q)); step(); close(); }\n','*y = 42; free(y); return get(y);','step(); fold(rd(y)); step(); step(); close();')
O='7655f'
SL='struct slot { int *q; };\n'
def h(nm,res,body,by,own,ens='',pre=''):
    cfd(O,nm,I+SL+pre+'int run(struct slot *z, int *y) { %s }'%body,res+'int32 run(struct slot* z, int32* y) { %s %s } by { %s }'%(own,ens,by))
RS=RD+'resource slot(z: struct slot*) { owns z->q; owns rd(z->q); }\n'; RV='resource slot(z: struct slot*) { owns z->q; views *(z->q); }\n'
OWN='consumes z->q; consumes *y; consumes allocation(y, 4);'; W='consumes z->q; consumes *y;'
h('F_f_nest',RS,'*y = 42; z->q = y; free(y); return *z->q;','step(); step(); fold(rd(y)); fold(slot(z)); step(); unfold(slot(z)); unfold(rd(z->q)); step(); close();',OWN)
h('F_f_view',RV,'*y = 42; z->q = y; free(y); return *z->q;','step(); step(); fold(slot(z)); step(); unfold(slot(z)); step(); close();',OWN)
h('F_f_nofold',RD,'*y = 42; z->q = y; free(y); return *z->q;','step(); step(); step(); step(); close();',OWN)
h('F_f_rdonly',RD,'*y = 42; z->q = y; free(y); return *z->q;','step(); step(); fold(rd(z->q)); step(); unfold(rd(z->q)); step(); close();',OWN)
AN='resource an(q: int32*) { owns *q; fact *q == 42; }\nresource rd(q: int32*) { views an(q); }\nresource slot(z: struct slot*) { owns z->q; owns rd(z->q); }\n'
h('F_w_an',AN,'*y = 42; z->q = y; *y = 7; return *z->q;','step(); step(); fold(an(y)); fold(rd(y)); fold(slot(z)); unfold(an(y)); step(); unfold(slot(z)); unfold(rd(z->q)); observe(an(z->q)); step(); close();',W,'ensures result == 42;')
h('F_w_nest',RS,'*y = 42; z->q = y; *y = 7; return *z->q;','step(); step(); fold(rd(y)); fold(slot(z)); step(); unfold(slot(z)); unfold(rd(z->q)); step(); close();',W,'ensures result == 42;')
