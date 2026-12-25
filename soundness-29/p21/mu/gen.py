import subprocess,os
S=os.environ['S']
def mk(n,mid,k,cell,fold,extra='',xk='',ens='result == result',calls=''):
    open(n+'.md','w').write(f'''# t

```c filename=t.c
#include <pthread.h>
struct holder {{ pthread_mutex_t mu; }};
int *get(void);

int one(struct holder *h) {{ int x = 2; pthread_mutex_init(&h->mu, 0); {mid} pthread_mutex_destroy(&h->mu); return x; }}
```

```click
target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
{cell}
verifying "t.c";
extern int32* get() {{ produces uninitialized(result[0..1]); }}
int32 one(struct holder* h) {{ owns h->mu; requires aligned(&h->mu, 8); ensures {ens}; }} by {{
 step(); step(); let i = {fold}; let {{ lifetime: l }} = step(pthread_mutex_init, {{ state: i }});
 {'step(); '*k}step(pthread_mutex_destroy, {{ lifetime: l }}); unfold(i); step(); close(); }}
```

```expect
pass
```
''')
c1='resource cell(q: int32*) { owns *q; }'; c2='resource cell(q: int32*) { field v: int32; owns *q; fact *q == v; }'
L=[]
for t,c,f in (('p',c1,'fold(cell(&x))'),('v',c2,'fold(cell(&x), { v: 2 })')):
    mk('no'+t,'',0,c,f); L.append('no'+t)
    for k in (1,2,3): mk(f'g{t}{k}','int *q = get();',k,c,f); L.append(f'g{t}{k}')
for n in L:
    r=[]
    for b in ('r319b','r319'):
        p=subprocess.run([f'{S}/bin/click-{b}','verify',n+'.md'],capture_output=True,text=True); o=(p.stdout+p.stderr); r.append((p.returncode,' | '.join(x.strip() for x in o.split('\n') if x.strip())[:260] if p.returncode else ''))
    print(n,r)
