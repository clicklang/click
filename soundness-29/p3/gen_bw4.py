exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_bw3.py').read().split("def loop(")[0].replace("7655c","7655d"))
UF='unfold(slot(z)); unfold(rd(z->q));'
K='int32 run(struct slot* z, int32* y%s) { consumes slot(z); %s %s } by { %s }'
def go(nm,body,by,sig='',ksig='',own='consumes *y; consumes allocation(y, 4);',ens=''):
    cfd(O,nm,H+'int run(struct slot *z, int *y%s) { %s }'%(sig,body),RD+SL+K%(ksig,own,ens,by))
for k in (1,2):
    go('F_straight%d'%k,'*y = 42; z->q = y; free(y); return *z->q;','step(); '*k+'unfold(slot(z)); step(); fold(rd(y)); fold(slot(z)); step(); %s step(); close();'%UF)
    go('T_straightr%d'%k,'*y = 42; z->q = y; int r = *z->q; free(y); return r;','step(); '*k+'unfold(slot(z)); step(); fold(rd(y)); fold(slot(z)); %s step(); step(); step(); step(); close();'%UF)
L='loop { decreases 1 - i; invariant 0 <= i and i <= 1; owns slot(z); initialize by close(); maintain by { unfold(slot(z)); step(); step(); fold(rd(y)); fold(slot(z)); close(); } } '
go('F_free','*y = 42; int i = 0; while (i < 1) { z->q = y; i = i + 1; } free(y); return *z->q;','step(); step(); step(); '+L+'step(); %s step(); close();'%UF)
# value: slot carries no fact, so keep the link through an invariant
RQ='resource slot(z: struct slot*, y: int32*) { owns z->q; owns rd(z->q); fact z->q == y; }\n'
