"""Lock programs. locks.py DIR
C_x: an everyday correct function.  W_x: a correct function given only the borrowed use of a mutex.
S_x: a caller that owns the mutex and has no thread running.
claims.py, if it is beside this file, adds more claims."""
import sys,os
D=sys.argv[1]; os.makedirs(D,exist_ok=True); cnt={}
HERE=os.path.dirname(os.path.abspath(__file__)); EX=os.path.join(HERE,'claims.py'); CLAIMS={}; GETS='0 == 0'; extra=lambda:None
if os.path.exists(EX): exec(open(EX).read())
HC='''#include <pthread.h>
struct counter { pthread_mutex_t mu; int value; };
struct pair { pthread_mutex_t mu; int a; int b; };
struct box { pthread_mutex_t mu; int *data; };
struct arr { pthread_mutex_t mu; int v[4]; };
struct ring { pthread_mutex_t mu; int head; int len; };
'''
HK='''target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
resource cs(c: struct counter*) { field value: int32; owns c->value; fact c->value == value; }
resource ps(c: struct pair*) { field a: int32; owns c->a; owns c->b; fact c->a == a; }
resource bs(c: struct box*) { field d: int32*; owns c->data; fact c->data == d; owns d[0..1]; }
resource as_(c: struct arr*) { field v0: int32; owns c->v[0..4]; fact c->v[0] == v0; }
resource rs(c: struct ring*) { field h: int32; fact c->head == h; owns c->head; owns c->len; fact 0 <= c->len and c->len <= 8; }
resource cell(p: int32*) { owns *p; }
verifying "%s.c";
'''
RES={'counter':('cs','{ value: c->value }'),'pair':('ps','{ a: c->a }'),'box':('bs','{ d: c->data }'),'arr':('as_','{ v0: c->v[0] }'),'ring':('rs','{ h: c->head }')}
def emit(n,c,k):
    open(f'{D}/{n}.c','w').write(HC+c); open(f'{D}/{n}.click','w').write(HK%n+k); cnt[n[0]]=cnt.get(n[0],0)+1
def lk(s='counter',c='c',i=1,acc='access'): return f'pthread_mutex_lock(&{c}->mu); ',f'let {{ guard: g{i}, state: s{i} }} = step(pthread_mutex_lock, {{ access: {acc} }}); unfold(s{i}); '
def ul(s='counter',c='c',i=1,acc='access'):
    r,f=RES[s]; f=(' , '+f.replace('c->',c+'->') if f else '')
    return f'pthread_mutex_unlock(&{c}->mu); ',f'let t{i} = fold({r}({c}){f}); step(pthread_mutex_unlock, {{ access: {acc}, guard: g{i}, state: t{i} }}); '
def use(s='counter',c='c',acc='access'): return f'owns {acc}: mutex_use(&{c}->mu, {RES[s][0]}({c})); '
class B:
    """builds the C text and the proof text side by side"""
    def __init__(s,*p): s.c='';s.k=''; [s.a(x) for x in p]
    def a(s,x):
        if isinstance(x,tuple): s.c+=x[0]; s.k+=x[1]
        else: s.c+=x+' '; s.k+='step(); '*(x.count(';')+x.count('int r = ')+x.count('int a = ')+x.count('int b = ')+x.count('int x = ')+x.count('int y = ')+x.count('int i = ')+x.count('int m = ')+(1 if '= c->v[n]' in x else 0)+x.count('int *e = '))
        return s
def fn(ret,name,cp,kp,body,con,ens):
    e=f'ensures {ens}; ' if ens else ''
    return f'{ret} {name}({cp}) {{ {body.c}}}\n', f'{"int32" if ret=="int" else ret} {name}({kp}) {{ {con}{e}}} by {{ {body.k}close(); }}\n'
def P(s='counter',extra=''):
    x=''.join(', '+t+' '+n for t,n in extra); return f'struct {s} *c'+''.join(f', {t} {n}' for t,n in extra), f'struct {s}* c'+''.join(f', {t.replace("int","int32") if "struct" not in t else t} {n}' for t,n in extra)
IN=lambda *n:[('int',x) for x in n]
def one(n,ret,body,ens,s='counter',ex=(),con='',twin='0 == 0',pre=('',''),kinds='FW'):
    """a function that is given only the borrowed permission, with a false claim and with a true one"""
    ens=CLAIMS.get(n,ens)
    for kd,e in zip(kinds,(ens,twin)):
        if e is None: continue
        c,k=fn(ret,'f',*P(s,ex),body(),use(s)+con,e); emit(f'{kd}_{n}',pre[0]+c,pre[1]+k)
def br(cond,a,b=None):
    b=b or B(); return (f'if ({cond}) {{ {a.c}}} '+(f'else {{ {b.c}}} ' if b.c else ''), f'branch {{ true => {{ {a.k}}} false => {{ {b.k}}} }} ')
def loop(cond,dec,inv,body): return (f'while ({cond}) {{ {body.c}}} ', f'loop {{ decreases {dec}; {inv} maintain by {{ {body.k}}} }} ')
R='int r = %s;'
def rd(e,s='counter'): return lambda: B(lk(s),'int r = '+e+';',ul(s),'return r;')
# ---- first lock through a borrowed permission
one('first','int',rd('c->value'),None); one('first_unlockval','int',rd('c->value'),None)
one('learned','int',rd('c->value'),None,con='requires c->value == 5; '); one('learned_arg','int',rd('c->value'),None,ex=IN('n'),con='requires c->value == n; ')
one('learned_range','int',rd('c->value'),None,con='requires 0 <= c->value and c->value <= 10; '); one('learned_ne','int',rd('c->value'),None,con='requires c->value != 0; ')
one('inc','int',lambda:B(lk(),'c->value = n;','int r = c->value;',ul(),'return r;'),None,ex=IN('n'),twin='result == n')
one('delta','int',lambda:B(lk(),'int r = c->value;','c->value = n;',ul(),'return r;'),None,ex=IN('n'))
one('exit_same','int',lambda:B(lk(),'c->value = 7;',ul(),'return 0;'),None); one('exit_old','int',rd('c->value'),None)
one('branch','int',lambda:B('int r = 0;',lk(),br('c->value == 0',B('r = 1;')),ul(),'return r;'),None,con='requires c->value == 0; ',twin='result == 0 or result == 1')
one('one_arm','int',lambda:B('int r = 0;',br('n == 1',B(lk(),'r = c->value;',ul(),('return r; ','step(); close(); '))),'return r;'),None,ex=IN('n'))
one('both_arms','int',lambda:B('int r = 0;',br('n == 1',B(lk(),'r = c->value;',ul(),('return r; ','step(); close(); ')),B(lk(i=2),'r = c->value;',ul(i=2))),'return r;'),None,ex=IN('n'))
# ---- two critical sections
T2=lambda mid:lambda:B(lk(),'int a = c->value;',ul(),*mid,lk(i=2),'int r = c->value;',ul(i=2),('int e = a == r; ','step(); ') if 0 else '', 'return r - r;') 
one('twice_set','int',lambda:B(lk(),'c->value = 3;',ul(),lk(i=2),'int r = c->value;',ul(i=2),'return r;'),None)
one('twice_second_old','int',lambda:B(lk(),ul(),lk(i=2),'int r = c->value;',ul(i=2),'return r;') if 0 else B(lk(),'c->value = c->value;',ul(),lk(i=2),'int r = c->value;',ul(i=2),'return r;'),None)
# ---- loops
def lp(body,pre=(),post=('return r;',)): return lambda: B(*pre,'int r = 0;','int i = 0;',loop('i < 3','3 - i','invariant 0 <= i and i <= 3; owns access: mutex_use(&c->mu, cs(c)); ',B(*body,'i = i + 1;')),*post)
one('loop','int',lp((lk(),'r = c->value;',ul())),None)
one('after_loop','int',lambda:B('int i = 0;',loop('i < 3','3 - i','invariant 0 <= i and i <= 3; ',B('i = i + 1;')),lk(),'int r = c->value;',ul(),'return r;'),None)
one('loop_inside','int',lambda:B(lk(),'int i = 0;',loop('i < 3','3 - i','invariant 0 <= i and i <= 3; ',B('i = i + 1;')),'int r = c->value;',ul(),'return r;'),None)
# ---- other payloads
one('pair','int',rd('c->b','pair'),None,s='pair')
one('ring','int',rd('c->len','ring'),None,s='ring',twin='0 <= result and result <= 8'); one('ring_empty','int',rd('c->len','ring'),None,s='ring',con='requires c->len == 0; ',twin='0 <= result and result <= 8')
one('ptr','int',lambda:B(lk('box'),'int *e = c->data;','int r = *e;',ul('box'),'return r;'),None,s='box'); one('ptr_same','int',lambda:B(lk('box'),'int r = c->data == p;',ul('box'),'return r;'),None,s='box',ex=[('int *','p')],con='requires c->data == p; ')
one('ptr_via','int',lambda:B(lk('box'),'int *e = c->data;','int r = *e;',ul('box'),'return r;'),None,s='box',ex=[('int *','p'),('int','n')],con='requires c->data == p; requires *p == n; ')
one('ptr_write','int',lambda:B(lk('box'),'int *e = c->data;','*e = 4;',('pthread_mutex_unlock(&c->mu); ','let t1 = fold(bs(c), { d: c->data }); step(pthread_mutex_unlock, { access: access, guard: g1, state: t1 }); '),'return 0;'),None,s='box')
one('array','int',rd('c->v[2]','arr'),None,s='arr'); one('array_i','int',rd('c->v[n]','arr'),None,s='arr',ex=IN('n'),con='requires 0 <= n and n < 4; ')
one('array_all','int',rd('c->v[n]','arr'),None,s='arr',ex=IN('n'),con='requires 0 <= n and n < 4; requires forall (k: int32) { 0 <= k and k < 4 implies c->v[k] == 0 }; ')
one('array_store','int',lambda:B(lk('arr'),'c->v[0] = 1;','int r = c->v[1];',ul('arr'),'return r;'),None,s='arr')
# ---- a with, a resource beside it, memory beside it
one('in_with','int',lambda:B(('int r = 0; ','step(); step(); '),(f'{lk()[0]}r = c->value; {ul()[0]}',f'with (cell(p)) {{ {lk()[1]}step(); {ul()[1]}}} '),'return r;'),None,ex=[('int *','p')],con='owns cell(p); ')
one('beside','int',lambda:B('*p = 3;',lk(),'int r = c->value;',ul(),'return r;'),None,ex=[('int *','p')],con='owns *p; ')
one('to_out','int',lambda:B(lk(),'*p = c->value;',ul(),'return 0;'),None,ex=[('int *','p')],con='owns *p; requires separate(memory(p[0..1]), memory(c->value)); ',twin='0 == 0')
# ---- two mutexes
E2=[('struct counter *','d')]; U2=use(c='d',acc='other')+'requires separate(memory(c->mu), memory(d->mu)); requires separate(memory(c->value), memory(d->mu)); requires separate(memory(c->value), memory(d->value)); requires separate(memory(c->mu), memory(d->value)); '
L=lambda i,c,a:lk(c=c,i=i,acc=a); U=lambda i,c,a:ul(c=c,i=i,acc=a)
one('two_seq','int',lambda:B(lk(),'c->value = 1;',ul(),L(2,'d','other'),'int r = d->value;',U(2,'d','other'),'return r;'),None,ex=E2,con=U2)
one('two_nest','int',lambda:B(lk(),L(2,'d','other'),'int r = d->value;',U(2,'d','other'),ul(),'return r;'),None,ex=E2,con=U2); one('two_nest_outer','int',lambda:B(lk(),L(2,'d','other'),'int r = c->value;',U(2,'d','other'),ul(),'return r;'),None,ex=E2,con=U2)
one('two_other','int',rd('c->value'),None,ex=E2,con=U2); one('two_learn','int',lambda:B(lk(),'int r = c->value;',ul(),L(2,'d','other'),'r = d->value;',U(2,'d','other'),'return r;'),None,ex=E2,con=U2+'requires d->value == 9; ')
# ---- across a call that locks; whole chains of verified functions
GET=lambda ens,nm='get':fn('int',nm,*P(),rd('c->value')(),use(),ens); SET=fn('void','put',*P('counter',IN('n')),B(lk(),'c->value = n;',ul(),''.join(()) or ('','step(); ')),use(),None)
def chain(n,body,ens,gets=None,twin='0 == 0',ex=(),con='',kinds='FW',more=('','')):
    ens=CLAIMS.get(n,ens)
    for kd,e in zip(kinds,(ens,twin)):
        if e is None: continue
        if kd=='z': continue
        g=GET((gets or GETS) if kd=='F' else '0 == 0'); c,k=fn('int','f',*P('counter',ex),body(),use()+con,e); emit(f'{kd}_{n}',g[0]+SET[0]+more[0]+c,g[1]+SET[1]+more[1]+k)
A='{ access: access }'
call=lambda t,f:(t+' ',('step(); ' if '=' in t else '')+f'step({f}, {A}); '+('step(); ' if '=' in t else ''))
D1=lambda t,f:B() 
chain('call_around_put',(lambda:B(call('int a = get(c);','get'),call('put(c, n);','put'),call('int b = get(c);','get'),'return a;')),None,ex=IN('n'))
chain('call_then_lock',(lambda:B(call('put(c, n);','put'),lk(),'int r = c->value;',ul(),'return r;')),None,ex=IN('n'),gets='0 == 0')
chain('call_then_lock_old',(lambda:B(call('put(c, n);','put'),lk(),'int r = c->value;',ul(),'return r;')),None,ex=IN('n'),gets='0 == 0')
chain('call_wrap',(lambda:B(call('int a = get(c);','get'),'return a;')),None)
chain('call_loop_plain',lambda:B('int r = 0;','int i = 0;',loop('i < 3','3 - i','invariant 0 <= i and i <= 3; ',B(('r = get(c); ',f'step(get, {A}); step(); '),call('put(c, n);','put'),'i = i + 1;')),'return r;'),'0 == 0',kinds='zC',ex=IN('n'))
# ---- publication: the payload is received by an acquire load
def pub(n,ens,kd,con='',tail=''):
    c='#include <stdatomic.h>\nstruct channel { atomic_int ready; int payload; };\nint f(struct channel *ch) { while (atomic_load_explicit(&ch->ready, memory_order_acquire) == 0) { } return ch->payload; }\n'
    k=f'resource pay(ch: struct channel*) {{ owns ch->payload; fact 0 <= ch->payload; }}\nint32 f(struct channel* ch) diverges {{ consumes subscriber(&ch->ready, pay(ch)); produces pay(ch); {con}ensures {ens}; }} by {{ loop diverges {{ owns subscriber(&ch->ready, pay(ch)); }} unfold(pay(ch)); step(); fold(pay(ch)); close(); }}\n'
    k0,k1=k.split('\n',1); open(f'{D}/{kd}_{n}.c','w').write(HC+c); open(f'{D}/{kd}_{n}.click','w').write((HK%f'{kd}_{n}').replace('verifying',k0+'\nverifying')+k1); cnt[kd]=cnt.get(kd,0)+1
pub('acquire','0 <= result','W'); pub('acquire_learned','0 <= result','W','requires ch->payload == 5; ')
# ---- never locks
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'everyday.py')).read()) if os.path.exists(os.path.join(os.path.dirname(os.path.abspath(__file__)),'everyday.py')) else None
extra()
print(cnt)
