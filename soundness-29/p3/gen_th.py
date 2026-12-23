import os
B='/tmp/claude-0/s/559362094638/scratchpad/p3/7645t/'
H='#include <pthread.h>\n#include <stddef.h>\nstruct cell { int value; };\nvoid *worker(void *p) { struct cell *q = p; q->value = 77; return NULL; }\nvoid sink(struct cell *p) { }\nint joinit(pthread_t h, struct cell *p) { pthread_join(h, NULL); sink(p); return 0; }\n'
K='target "x86_64-unknown-linux-gnu";\nruntime "modeled-pthread";\nverifying "p.c";\nvoid *worker(void *p) { owns (p as (struct cell *))->value; }\nvoid sink(struct cell *p) { consumes p->value; }\n'
LP='loop { invariant 0 <= i and i <= 2; decreases 2 - i; %s}'
def c(n,body,after='step(); step(); step(); close();',ex='',pre='',tail='pthread_join(h, NULL); sink(p);',h=H.replace('int joinit(pthread_t h, struct cell *p) { pthread_join(h, NULL); sink(p); return 0; }\n','')):
    d=B+n; os.makedirs(d,exist_ok=True); open(d+'/e','w').write(n)
    open(d+'/p.c','w').write(h+'int run(struct cell *p) { pthread_t h; int i = 0; int rc; rc = pthread_create(&h, NULL, worker, p); if (rc != 0) return 0; %s %s return 1; }\n'%(body,tail))
    open(d+'/p.click','w').write(K+'int32 run(struct cell *p) { consumes p->value; ensures result == 0 or result == 1; } by { step(); step(); step(); step(); step(); step(); if rc == 0 { step_until(loop(0).entry); %s %s } else { step(); step(); close(); } }\n'%(LP%ex,after))
J='pthread_join(h, NULL); sink(p);'
c('F_base','while (i < 2) { %s i++; }'%J); c('F_if','while (i < 2) { if (i == 0) { %s } i++; }'%J); c('F_iflast','while (i < 2) { if (i == 1) { %s } i++; }'%J); c('F_nofinal','while (i < 2) { %s i++; }'%J,tail='',after='step(); close();'); c('F_do','do { %s i++; } while (i < 2);'%J)
c('F_for','for (i = 0; i < 2; i++) { %s }'%J); c('F_forinc','for (i = 0; i < 2; pthread_join(h, NULL), sink(p), i++) { }'); c('F_detach','while (i < 2) { pthread_detach(h); i++; }'); c('F_cont','while (i < 2) { i++; if (i == 1) { %s continue; } }'%J)
c('F_brk','while (i < 2) { %s break; }'%J); c('F_goto','while (i < 2) { %s goto out; } out: ;'%J); c('F_leak','while (i < 2) { %s i++; }'%J,tail='',after='step(); close();')
c('F_inner','while (i < 2) { int j = 0; while (j < 2) { %s j++; } i++; }'%J,ex='maintain by { step(); loop { invariant 0 <= j and j <= 2; decreases 2 - j; } step(); close(); } ')
c('F_replace','while (i < 2) { %s rc = pthread_create(&h, NULL, worker, p); i++; }'%J); c('F_two','pthread_t g; while (i < 2) { g = h; pthread_join(g, NULL); sink(p); i++; }')
c('T_brk','while (i < 2) { %s return 1; }'%J); c('T_none','while (i < 2) { i++; }'); c('T_empty','for (i = 0; i < 2; i++) { }')
