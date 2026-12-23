exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_bw2.py').read().split("# loops: a borrow")[0].replace("O,'7655b'","").replace("7655b","7655c")); O='7655c'
src=open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_bw2.py').read()
for l in src.split('\n'):
    if l.startswith(('RV=','A=','B=','TH=')): exec(l)
def loop(nm,res,openb,shut,own,rd,body='z->q = y; i = i + 1;',tail='step(); %s step(); close();',bs='step(); step();',C=None,ens=''):
    cfd(O,nm,H+(C or 'int run(struct slot *z, int *y) { *y = 42; int i = 0; while (i < 1) { %s } free(y); return *z->q; }'%body),
     RD+res+'int32 run(struct slot* z, int32* y) { consumes slot(z); consumes *y; consumes allocation(y, 4); %s } by { step(); step(); step(); loop { decreases 1 - i; invariant 0 <= i and i <= 1; %s initialize by close(); maintain by { %s %s %s close(); } } %s }'%(ens,own,openb,bs,shut,tail%rd))
UF='unfold(slot(z)); unfold(rd(z->q));'
loop('F_loop',SL,'unfold(slot(z));','fold(rd(y)); fold(slot(z));','owns slot(z);',UF)
loop('F_loopy',SL,'unfold(slot(z));','fold(rd(y)); fold(slot(z));','owns slot(z); owns *y;',UF)
loop('F_loopyv',SL,'unfold(slot(z));','fold(rd(y)); fold(slot(z));','owns slot(z); views *y;',UF)
loop('F_loopa',SL,'unfold(slot(z));','fold(rd(y)); fold(slot(z));','owns slot(z); owns *y; owns allocation(y, 4);',UF)
loop('F_loopv',RV.replace('vs(','slot('),'unfold(slot(z));','fold(slot(z));','owns slot(z); owns *y;','unfold(slot(z));')
loop('F_loopv0',RV.replace('vs(','slot('),'unfold(slot(z));','fold(slot(z));','owns slot(z);','unfold(slot(z));')
loop('T_nostore',SL,'unfold(slot(z));','fold(slot(z));','owns slot(z);',UF,body='i = i + 1;',bs='step();')
# controls: same code, straight line
cfd(O,'F_straight',H+'int run(struct slot *z, int *y) { *y = 42; z->q = y; free(y); return *z->q; }',RD+SL+'int32 run(struct slot* z, int32* y) { consumes slot(z); consumes *y; consumes allocation(y, 4); } by { step(); step(); unfold(slot(z)); step(); fold(rd(y)); fold(slot(z)); step(); %s step(); close(); }'%UF)
for nm,ens in (('ens','ensuring { owns slot(z); } '),('ens2','ensuring { owns slot(z); owns *y; } '),('plain','')):
  for k in (1,2):
    cfd(O,'F_br_%s%d'%(nm,k),H+'int run(struct slot *z, int *y, int c) { *y = 42; if (c > 0) { z->q = y; } free(y); return *z->q; }',RD+SL+'int32 run(struct slot* z, int32* y, int32 c) { consumes slot(z); consumes *y; consumes allocation(y, 4); } by { %sbranch %s{ true => { unfold(slot(z)); step(); fold(rd(y)); fold(slot(z)); } false => { } } step(); %s step(); close(); }'%('step(); '*k,ens,UF))
# end to end through the refinement that drops `from`
cfd(O,'F_refrun',H+'int run(struct slot *z, int *y, void (*cb)(struct slot *, int *)) { *y = 42; cb(z, y); free(y); return *z->q; }',RV+A+B+TH+'int32 run(struct slot* z, int32* y, void (*cb)(struct slot*, int32*)) { requires A(cb); consumes z->q; consumes *y; consumes allocation(y, 4); } by { apply(ab(cb)); step(); step(); step(B); step(); unfold(vs(z)); step(); close(); }')
