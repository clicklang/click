exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_bw.py').read().split("S='resource slot")[0].replace("O='7655'","O='7655b'"))
SL='resource slot(z: struct slot*) { owns z->q; owns rd(z->q); }\n'; RD='resource rd(q: int32*) { views *q; }\n'
H='#include <stdlib.h>\nstruct slot { int *q; };\n'
GET='int32 get(struct slot* z) { owns slot(z); } by { unfold(slot(z)); unfold(rd(z->q)); step(); fold(rd(z->q)); fold(slot(z)); close(); }\n'
GC='int get(struct slot *z) { return *z->q; }\n'
# loops: a borrow put in a slot by the loop body, then the memory is freed
def loop(nm,res,openb,shut,own='owns slot(z);',cond='i < 1',post='get(z)',pre='',mt=''):
    cfd(O,nm,H+GC+'int run(struct slot *z, int *y) { *y = 42; int i = 0; while (i < 1) { z->q = y; i = i + 1; } free(y); return get(z); }',
     RD+res+GET.replace('slot(z)','slot(z)')+'int32 run(struct slot* z, int32* y) { owns slot(z); consumes *y; consumes allocation(y, 4); } by { step(); step(); step(); loop { decreases 1 - i; invariant 0 <= i and i <= 1; %s initialize by close(); maintain by { %s step(); step(); %s close(); } } step(); step(); close(); }'%(own,openb,shut))
loop('F_loop',SL,'unfold(slot(z));','fold(rd(y)); fold(slot(z));')
loop('F_loopy',SL,'unfold(slot(z));','fold(rd(y)); fold(slot(z));',own='owns slot(z); owns *y;')
loop('F_loopv','resource slot(z: struct slot*) { owns z->q; views *(z->q); }\n','unfold(slot(z));','fold(slot(z));',own='owns slot(z); owns *y;')
# same thing in a branch join
BR='int run(struct slot *z, int *y, int c) { *y = 42; if (c > 0) { z->q = y; } free(y); return get(z); }'
for nm,ens in (('ens','ensuring { owns slot(z); } '),('ens2','ensuring { owns slot(z); owns *y; } '),('plain','')):
    cfd(O,'F_br_'+nm,H+GC+BR,RD+SL+GET+'int32 run(struct slot* z, int32* y, int32 c) { owns slot(z); consumes *y; consumes allocation(y, 4); } by { step(); step(); step(); branch %s{ true => { unfold(slot(z)); step(); fold(rd(y)); fold(slot(z)); } false => { } } step(); step(); close(); }'%ens)
# named contract / function pointer
NC='contract void Put(struct slot* z, int32* q) { owns slot(z); views *q; }\n'
PUT='void put(struct slot* z, int32* q) { owns slot(z); views *q; } by { unfold(slot(z)); step(); step(); fold(rd(q)); fold(slot(z)); close(); }\n'
PC='void put(struct slot *z, int *q) { z->q = q; }\n'
RP='int run(struct slot *z, int *y, void (*cb)(struct slot *, int *)) { *y = 42; cb(z, y); free(y); return get(z); }'
for nm,st in (('auto','step(); step(); step(); step(); step(); close();'),('named','step(); step(); step(Put); step(); step(); close();'),('until','step_until(function.exit); close();')):
    cfd(O,'F_fp_'+nm,H+GC+PC+RP,RD+SL+GET+NC+PUT+'int32 run(struct slot* z, int32* y, void (*cb)(struct slot*, int32*)) { requires Put(cb); owns slot(z); consumes *y; consumes allocation(y, 4); } by { %s }'%st)
# refinement drops the `from`
RV='resource vs(z: struct slot*) { owns z->q; views *(z->q); }\n'
A='contract void A(struct slot* z, int32* q) { consumes z->q; views *q as input; produces vs(z) from input; }\n'
B='contract void B(struct slot* z, int32* q) { consumes z->q; views *q; produces vs(z); }\n'
B2=RD+'resource ns(z: struct slot*) { owns z->q; owns rd(z->q); }\ncontract void B(struct slot* z, int32* q) { consumes z->q; views *q; produces ns(z); }\n'
TH='theorem ab(cb: void (*)(struct slot*, int32*)) { requires A(cb); ensures B(cb) by { reveal(A(cb)); reveal(B(cb)); close(); } }\n'
cfd(O,'F_ref_from',H+PC,RV+A+B+TH+'void put(struct slot* z, int32* q) { owns z->q; }')
cfd(O,'F_ref_nest',H+PC,RV+A+B2+TH+'void put(struct slot* z, int32* q) { owns z->q; }')
cfd(O,'T_ref_same',H+PC,RV+A+B.replace('views *q;','views *q as input;').replace('vs(z);','vs(z) from input;')+TH+'void put(struct slot* z, int32* q) { owns z->q; }')
# populations: one unit of an observed family with a borrow in its body
P='authorized resource tk(q: int32*) { views *q; }\n'
MK='void mk(int32* q) { owns authority(tk(q)); requires count(tk(q)) == 0; views *q; produces tk(q); ensures count(tk(q)) == 1; } by { create(tk(q)); step_until(function.exit); close(); }\n'
RT='int32 rt(int32* q) { %s consumes tk(q); ensures true; } by { unfold(tk(q)); step(); close(); }\n'
cc='#include <stdlib.h>\nvoid mk(int *q) {}\nint rt(int *q) { return *q; }\nint run(int *y) { *y = 42; mk(y); free(y); return rt(y); }'
for nm,o,mk in (('obs','owns authority(tk(q));',MK),('nocount','',MK.replace('requires count(tk(q)) == 0; ','').replace(' ensures count(tk(q)) == 1;','')),('fold','owns authority(tk(q));',MK.replace('create(','fold('))):
    cfd(O,'F_pop_'+nm,cc,P+mk+RT%o+'int32 run(int32* y) { owns authority(tk(y)); requires count(tk(y)) == 0; consumes *y; consumes allocation(y, 4); } by { step(); step(); step(); step(); step(); close(); }')
# match
M='spec enum Mode { Off, On(Integer) }\n'
MR='resource slot(z: int32*, q: int32*) { field m: Mode; match m { Mode::Off => { owns *z; }, Mode::On(n) => { owns *z; %s fact n == 1; }, } }\n'
for nm,b,op in (('own','owns rd(q);','unfold(rd(q));'),('view','views *q;','')):
  for nm2,e in (('',''),('d',' ensures s.m == Mode::On(1);')):
    cfd(O,'F_match_%s%s'%(nm,nm2),'#include <stdlib.h>\nvoid wrap(int *z, int *q) {}\nint get(int *z, int *q) { return *q; }\nint run(int *z, int *y) { *y = 42; wrap(z, y); free(y); return get(z, y); }',
     RD+M+MR%b+'void wrap(int32* z, int32* q) { consumes *z; views *q; produces s: slot(z, q);%s } by { %s let s = fold(slot(z, q), { m: Mode::On(1) }); step_until(function.exit); close(); }\n'%(e,'fold(rd(q));' if 'own'==nm else '')+
     'int32 get(int32* z, int32* q) { consumes s: slot(z, q); requires s.m == Mode::On(1); } by { unfold(s); %s step(); close(); }\nint32 run(int32* z, int32* y) { consumes *z; consumes *y; consumes allocation(y, 4); } by { step(); step(); step(); step(); step(); close(); }'%op)
# threads
T='target "x86_64-unknown-linux-gnu";\nruntime "modeled-pthread";\n'
P2='resource ans(q: int32*) { owns *q; }\n'
for nm,bd in (('vans','views ans(q);'),('ord','owns r1(q);')):
  pre=P2+('resource r1(q: int32*) { views ans(q); }\n' if nm=='ord' else '')+'authorized resource tk(q: int32*) { %s }\n'%bd
  for k in ('','from'):
    if nm=='ord' and k: continue
    cfd(O,'F_pop2_%s%s'%(nm,k),cc,pre+'void mk(int32* q) { owns authority(tk(q)); requires count(tk(q)) == 0; views ans(q)%s; produces tk(q)%s; ensures count(tk(q)) == 1; } by { %screate(tk(q)); step_until(function.exit); close(); }\nint32 rt(int32* q) { owns authority(tk(q)); requires count(tk(q)) == 1; owns tk(q); } by { step(); close(); }\nint32 run(int32* y) { owns authority(tk(y)); requires count(tk(y)) == 0; consumes *y; consumes allocation(y, 4); } by { step(); step(); fold(ans(y)); step(); step(); unfold(ans(y)); step(); close(); }'%(' as i' if k else '',' from i' if k else '','fold(r1(q)); ' if nm=='ord' else ''))
TC='#include <pthread.h>\n#include <stddef.h>\n#include <stdlib.h>\nstruct cell { int value; int *q; };\nvoid *w(void *p) { struct cell *c = p; c->q = &c->value; return NULL; }\nint get(struct cell *c) { return *c->q; }\n'
for nm,cl,by in (('nest','owns nest(p as (struct cell *));','fold(rd(c->q)); fold(nest(c));'),):
  for k,(pr) in enumerate(('consumes (p as (struct cell *))->q; views (p as (struct cell *))->value; produces nest(p as (struct cell *));','owns nest(p as (struct cell *)); views (p as (struct cell *))->value;')):
    cfd(O,'F_thr_%s%d'%(nm,k),TC+'int run(struct cell *c) { pthread_t t; c->value = 42; if (pthread_create(&t, NULL, w, c) != 0) { return 0; } (void)pthread_join(t, NULL); c->value = 7; return get(c); }',
     T+RD+'resource nest(c: struct cell*) { owns c->q; owns rd(c->q); }\nvoid* w(void* p) { %s } by { step(); %s step(); %s step_until(function.exit); close(); }\nint32 get(struct cell* c) { owns nest(c); } by { unfold(nest(c)); unfold(rd(c->q)); step(); fold(rd(c->q)); fold(nest(c)); close(); }\nint32 run(struct cell* c) { owns c->value; consumes %s; } by { step_until(function.exit); close(); }'%(pr,'unfold(nest(c));' if k else '',by,'nest(c)' if k else 'c->q'))
