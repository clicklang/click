import os,glob
for f in glob.glob('*.click')+glob.glob('*.c'): os.remove(f)
E='step_until(function.exit); close(); '
def P(n,body,cl,by):
    open(n+'.c','w').write('#include <pthread.h>\n#include <stddef.h>\nint s; int t;\nstruct box { pthread_mutex_t mu; };\nvoid tk(void); void gv(void);\nint f(struct box *p, int n) { int r; r = 0; '+body+' }\n')
    open(n+'.click','w').write(f'''target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "{n}.c" as file;
extern void tk() {{ consumes file::s; }}
extern void gv() {{ produces file::s; }}
resource gs(k: int32) {{ field v: int32; owns file::s; fact file::s == v; }}
int32 f(struct box* p, int32 n) {{ owns p->mu; requires aligned(&p->mu, 8); owns a: gs(0); {cl} }} by {{ step(); step(); {by} }}
''')
I='pthread_mutex_init(&p->mu, 0); '; L='pthread_mutex_lock(&p->mu); '; U='pthread_mutex_unlock(&p->mu); '; D='pthread_mutex_destroy(&p->mu); '
i='let { lifetime: m } = step(pthread_mutex_init, { state: a }); '; s='step(); '
O='unfold(a); '; F='let a = fold(gs(0), { v: file::s }); '
end=s+'close(); '
P('mi_T',I+L+'r = s; '+U+D+'return r;','',i+s+O+s+F+s*3+'close(); ')
P('mi_T2',I+L+U+D+'r = s; return r;','',i+s*3+O+s+F+s+'close(); ')
P('mi_T3',I+L+'s = 5; '+U+L+'r = s; '+U+D+'return r;','ensures result == 5; ',i+s+O+s+F+s*2+O+'@'.replace('@','')+s+F+s*3+'close(); ')
P('mi_F',I+'r = s; '+D+'return r;','',i+s*3+'close(); ')
P('mi_G',I+L+U+'r = s; '+D+'return r;','',i+s*5+'close(); ')
P('mi_H',I+L+'tk(); r = s; gv(); '+U+D+'return r;','',i+s+O+s*3+F+s*3+'close(); ')
P('mi_T4',I+L+'tk(); gv(); r = s; '+U+D+'return r;','',i+s+O+s*3+F+s*3+'close(); ')
B=lambda a,b:'branch ensuring { owns a: gs(0); owns p->mu; owns file::t; } { true => { '+a+'} false => { '+b+'} } '
P('mb_T','if (n) { '+I+D+'} else { t = 2; } r = s; return r;','owns file::t; ',B(i+s,s)+O+s+F+s+'close(); ')
P('mb_T2','if (n) { '+I+L+U+D+'} else { t = 2; } r = s; return r;','owns file::t; ',B(i+s*3,s)+O+s+F+s+'close(); ')
P('mb_T3',I+L+'if (n) { tk(); gv(); } else { t = 2; } r = s; '+U+D+'return r;','owns file::t; ',i+s+O+'branch ensuring { owns file::s; owns file::t; } { true => { step(); step(); } false => { step(); } } '+s+F+s*3+'close(); ')
P('mb_F',I+L+'if (n) { tk(); } else { tk(); } r = s; gv(); '+U+D+'return r;','owns file::t; ',i+s+O+'branch ensuring { owns file::t; } { true => { step(); } false => { step(); } } '+s*2+F+s*3+'close(); ')
