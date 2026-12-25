import os,glob
for f in glob.glob('*.click')+glob.glob('*.c'): os.remove(f)
def P(n,body,by,cl='consumes file::s.value;',wc='consumes file::s.value;'):
    open(n+'.c','w').write('#include <pthread.h>\n#include <stddef.h>\nstruct cell { int value; }; struct cell s; int t;\nvoid gv(void);\nvoid *w(void *a) { struct cell *p = a; p->value = 3; return NULL; }\nint f(struct cell *q) { int r; r = 0; pthread_t h; '+body+' }\n')
    open(n+'.click','w').write(f'''target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "{n}.c" as file;
extern void gv() {{ produces file::s.value; }}
void* w(void* a) {{ {wc} ensures result == 0; }} by {{ step_until(function.exit); close(); }}
int32 f(struct cell* q) {{ requires q == file::s; {cl} }} by {{ {by} }}
''')
E='step_until(function.exit); close(); '
B='step(); step(); step(); step(); branch { true => { '+E+'} false => {} } '
C='if (pthread_create(&h, NULL, w, q) != 0) { return 0; } '
for wc,x in (('consumes (a as (struct cell *))->value;','c'),('owns (a as (struct cell *))->value;','o')):
    cl='consumes q->value;' if x=='c' else 'owns q->value;'
    P('th_%s_T'%x,C+'pthread_join(h, NULL); return 0;',B+E,cl if x=='o' else cl,wc)
    P('th_%s_F'%x,C+'r = s.value; pthread_join(h, NULL); return r;',B+E,cl,wc)
    P('th_%s_%s'%(x,'G' if x=='c' else 'T2'),C+'pthread_join(h, NULL); r = s.value; return r;',B+E,cl,wc)
    if x=='c': P('th_c_T2',C+'pthread_join(h, NULL); gv(); r = s.value; return r;',B+E,cl,wc)

P('th_o_H',C+'t = s.value; pthread_join(h, NULL); return 0;',B+E,'owns q->value; owns file::t;','owns (a as (struct cell *))->value;')
P('th_o_T3',C+'t = 1; pthread_join(h, NULL); return s.value;',B+E,'owns q->value; owns file::t;','owns (a as (struct cell *))->value;')
P('th_o_T4','if (pthread_create(&h, NULL, w, q) != 0) { t = 1; } else { pthread_join(h, NULL); } return s.value;','step(); step(); step(); step(); branch ensuring { owns q->value; owns file::t; } { true => { step(); } false => { step(); } } '+E,'owns q->value; owns file::t;','owns (a as (struct cell *))->value;')

P('th_h_F',C+'gv(); r = s.value; pthread_join(h, NULL); return r;',B+E,'owns q->value;','owns (a as (struct cell *))->value;')
