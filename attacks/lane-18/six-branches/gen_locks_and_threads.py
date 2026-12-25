import os,glob
for f in glob.glob('*.click')+glob.glob('*.c'): os.remove(f)
C='''#include <pthread.h>
#include <stddef.h>
int s;
struct box { pthread_mutex_t mu; int n; };
struct cell { int n; int *d; };
void mess(int *d); int rdi(int *q);
'''
K='''target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
import click::separation;
verifying "%s.c" as file;
extern void mess(int32* d) { consumes *d; produces uninitialized(*d); }
extern int32 rdi(int32* q) { views *q; }
resource li(p: int32*) { owns *p; }
resource hi(k: int32) { field t: int32; let q: int32* where 0 == 0; owns li(q); }
resource hn(k: int32) { let q: int32* where 0 == 0; owns li(q); }
resource wr(k: int32) { field t: int32; owns hn(k); }
resource gs(k: int32) { field t: int32; owns file::s; }
'''
AS='(argument as (int32 *))'
def P(n,c,k): open(n+'.c','w').write(C+c); open(n+'.click','w').write(K%n+k)
L='let { guard: g, state: h } = step(pthread_mutex_lock, { access: access }); '
L2='let { guard: g2, state: h2 } = step(pthread_mutex_lock, { access: access }); '
U='step(pthread_mutex_unlock, { access: access, guard: g, state: h }); '
U2='step(pthread_mutex_unlock, { access: access, guard: g2, state: h2 }); '
E='step_until(function.exit); close(); '
lock='pthread_mutex_lock(&p->mu); '; un='pthread_mutex_unlock(&p->mu); '
OP='let { q: a } = unfold(h); unfold(li(a)); fold(li(a)); let h = fold(hi(0), { t: 0 }); '
def M(n,body,by,st='hi(0)',extra=''):
    P(n,f'int f(struct box *p) {{ {body} }}\n',f'int32 f(struct box* p) {{ owns access: mutex_use(&p->mu, {st}); {extra} }} by {{ {by} }}\n')
# hidden pointer behind a mutex
two=lock+un+lock+un+'return 0;'
N='let { q: a } = unfold(h); let h = fold(hi(0), { t: 0 }); '
N2='let { q: b } = unfold(h2); @let h2 = fold(hi(0), { t: 0 }); '
M('mx_T',two,L+N+U+L2+N2.replace('@','')+U2+E)
M('mx_F',two,L+N+U+L2+N2.replace('@','have a == b by close(); ')+U2+E)
M('mx_K',lock+un+'return 0;',L+N+'let { q: b } = unfold(h); have a == b by close(); let h = fold(hi(0), { t: 0 }); '+U+E)
# a global behind a mutex, read at various points
G='unfold(h); '; FG='let h = fold(gs(0), { t: 0 }); '; G2='unfold(h2); '; FG2='let h2 = fold(gs(0), { t: 0 }); '
M('mg_T','int r; r = 0; '+lock+'r = s; '+un+'return r;','step(); step(); '+L+G+'step(); '+FG+U+E,'gs(0)')
M('mg_F',lock+un+'return s;',L+U+E,'gs(0)')
M('mg_G','int r; r = 0; '+lock+'mess(&s); r = s; '+un+'return r;','step(); step(); '+L+G+'step(); step(); '+FG+U+E,'gs(0)')
M('mg_H',lock+'mess(&s); '+un+'return 0;',L+G+'step(); '+FG+U+E,'gs(0)')
M('mg_I',lock+'s = 5; '+un+lock+'int r = s; '+un+'return r;',L+G+'step(); '+FG+U+L2+G2+'have s == 5 by close(); step(); '+FG2+U2+E,'gs(0)')
M('mg_J','s = 5; '+lock+un+'return s;','step(); '+L+G+'have s == 5 by close(); '+FG+U+E,'gs(0)',extra='')
M('mg_T2',lock+'mess(&s); s = 1; '+un+'return 0;',L+G+'step(); step(); '+FG+U+E,'gs(0)')
# a worker takes the hidden pointer or the global
W='void *worker(void *argument) { %s return NULL; }\nint run(int *x) { pthread_t handle; if (pthread_create(&handle, NULL, worker, NULL) != 0) return 0; (void)pthread_join(handle, NULL); return %s; }\n'
def T(n,wc,ret,wk,rk,pre,post,wby=''):
    wk=wk.replace('AS',AS)
    P(n,W%(wc,ret),f'void *worker(void *argument) {{ {wk} }} by {{ {wby} {E}}}\nint32 run(int32* x) {{ {rk} }} by {{ {pre} step(); step(); branch {{ true => {{ {E} }} false => {{ }} }} step(); {post} {E}}}\n')
FX='fold(li(x)); fold(hn(0));'; UX='let { q: z } = unfold(hn(0)); unfold(li(z)); '
T('th_T','','0','owns hn(0);','consumes *x; ensures 0 == 0;',FX,UX)
T('th_F','','0','owns hn(0);','consumes *x; ensures 0 == 0;',FX,UX+'have z == x by close(); ')
T('th_G','','*x','owns hn(0);','consumes *x; ensures 0 == 0;',FX,UX)
AS='(argument as (int32 *))'
W=W.replace('NULL, worker, NULL','NULL, worker, &s').replace('worker, &s)','worker, &s)')
T('tg_T','int *q = argument; *q = 1;','s','consumes uninitialized(*AS); produces *AS;','consumes file::s;','','')
T('tg_F','mess(argument);','s','consumes *AS;','consumes file::s;','','')
T('tg_G','mess(argument);','rdi(&s)','consumes *AS; produces uninitialized(*AS);','consumes file::s;','','')
T('tg_H','int *q = argument; *q = 6;','s','owns *AS;','owns file::s; requires s == 5; ensures result == 5 or result == 0;','','')
FS='fold(li(&file::s)); fold(hn(0));'
T('tgh_T','','0','owns hn(0);','consumes file::s; ensures 0 == 0;',FS,UX)
T('tgh_F','','s','owns hn(0);','consumes file::s; ensures 0 == 0;',FS,UX)
T('tgh_G','','s','consumes hn(0);','consumes file::s; ensures 0 == 0;',FS,'')

HW='fold(hn(0)); let h = '
M('mw_T',two,L+'unfold(h); let { q: a } = unfold(hn(0)); fold(hn(0)); let h = fold(wr(0), { t: 0 }); '+U+L2+'unfold(h2); let { q: b } = unfold(hn(0)); fold(hn(0)); let h2 = fold(wr(0), { t: 0 }); '+U2+E,'wr(0)')
M('mw_F',two,L+'unfold(h); let { q: a } = unfold(hn(0)); fold(hn(0)); let h = fold(wr(0), { t: 0 }); '+U+L2+'unfold(h2); let { q: b } = unfold(hn(0)); have a == b by close(); fold(hn(0)); let h2 = fold(wr(0), { t: 0 }); '+U2+E,'wr(0)')
