exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='b16n'
C='''#include <pthread.h>
struct box { pthread_mutex_t mu; int *q; };
void put(struct box *p) {
    %s
    pthread_mutex_lock(&p->mu);
    p->q = (int *)%s;
    pthread_mutex_unlock(&p->mu);
}
int get(struct box *p) {
    int r;
    pthread_mutex_lock(&p->mu);
    r = *p->q;
    pthread_mutex_unlock(&p->mu);
    return r;
}
void clobber(void);
int run(struct box *p) {
    put(p);
    clobber();
    return get(p);
}
'''
K='''resource reader(q: int32*) { views *q; %s }
resource state(p: struct box*) { field current: int32*; owns p->q; owns reader(p->q); fact p->q == current; }
void put(struct box* p) { owns access: mutex_use(&p->mu, state(p)); } by {
    %s
    let { guard: guard, state: held } = step(pthread_mutex_lock, { access: access });
    unfold(held);
    step();
    XFOLD
    let next = fold(state(p), { current: p->q });
    step(pthread_mutex_unlock, { access: access, guard: guard, state: next });
    step_until(function.exit); close();
}
int32 get(struct box* p) { owns access: mutex_use(&p->mu, state(p)); %s } by {
    step();
    let { guard: guard, state: held } = step(pthread_mutex_lock, { access: access });
    unfold(held); unfold(reader(p->q));
    step();
    fold(reader(p->q));
    let next = fold(state(p), { current: p->q });
    step(pthread_mutex_unlock, { access: access, guard: guard, state: next });
    step(); close();
}
extern void clobber() { ensures 1 == 1; }
int32 run(struct box* p) { owns access: mutex_use(&p->mu, state(p)); %s } by {
    step(put, { access: access }); step(); step(get, { access: access }); step(); close();
}
'''
for nm,d,v in (('c','const int x = 3;','&x'),('n','int x = 3;','&x'),('ca','const int x[2] = {3, 4};','x')):
  for f,fa,e in (('','',''),('f','fact *q == 3;','ensures result == 3;')):
    for i in (1,2):
     for w,xf in enumerate(['fold(reader(&x));','fold(reader(&x)); have p->q == &x by { close(); }','fold(reader(x));','have p->q == &x by { close(); } fold(reader(p->q));']):
       cfd(O,'F_%s%s%d%d'%(nm,f,i,w),C%(d,v),(K%(fa,'step(); '*i,e,e)).replace('XFOLD',xf))
import glob
for p in glob.glob('/tmp/claude-0/s/559362094638/scratchpad/p3/b16n/*/p.click'):
    s=open(p).read(); open(p,'w').write('target "x86_64-unknown-linux-gnu";\nruntime "modeled-pthread";\n'+s) if 'modeled' not in s else None
