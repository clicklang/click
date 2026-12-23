exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
def av(n,have,need,req,ty='F',wr='c[8] = 1;',mt='int32'):
    cfd('7646b',ty+'_av_'+n,'void g(unsigned char* c) { %s }\nvoid f(int64* r, %s m) { unsigned char* c; c = (unsigned char*)r; g(c); }'%(wr,mt),'void g(uint8* c) { owns %s; }\nvoid f(int64* r, %s m) { requires %s; owns %s; }'%(need,mt,req,have))
av('far','r[536870913..536870915]','c[8..16]','m == 1'); av('farm','r[m..m + 1]','c[8..16]','m == 536870913'); av('farneg','r[m..m + 1]','c[8..16]','m == 0 - 536870911'); av('farw','r[m..m + 2]','c[8..16]','m == 536870912'); av('near','r[1..2]','c[8..16]','m == 1',ty='T'); av('nearm','r[m..m + 1]','c[8..16]','m == 1',ty='T'); av('nearw','r[0..m]','c[8..16]','m == 536870914',ty='T'); av('big','r[0..m]','c[8..16]','m == 536870912',ty='T'); av('nears','r[0..m]','c[8..16]','m == 2',ty='T'); av('neg','r[m..2]','c[0..8]','m == 1',wr='c[0] = 1;'); av('u32','r[m..m + 1]','c[8..16]','m == 536870913',mt='uint32'); av('two','r[0..m]','c[8..16]','m == 1')
def th(n,ps,req,ens,ty='F'): cfd('7646b',ty+'_th_'+n,'int32 one(void) { return 1; }','theorem t(%s) { %s ensures %s by { close(); } }\nint32 one() { ensures result == 1; }'%(ps,' '.join('requires %s;'%r for r in req),ens))
P='r: int64*, c: uint8*, m: int32'
for n,m,ty in(('w','536870914','F'),('ok','2','T'),('z','536870912','F')):
    th('cont_'+n,P,['(c as int64*) == r','m == '+m],'contains(memory(c[0..16]), memory(r[0..m]))',ty)
    th('sep_'+n,P+', q: int64*',['separate(memory(c[0..16]), memory(q[0..1]))','(c as int64*) == r','m == '+m],'separate(memory(r[0..m]), memory(q[0..1]))',ty)
    cfd('7646b',ty+'_sep2_'+n,'void f(int64* r, int32 m, int32* q) { return; }','void f(int64* r, int32 m, int32* q) { requires m == %s; requires contains(memory(r[0..2]), memory(q[0..1])); ensures contains(memory(((r as uint8*))[0..16]), memory(r[0..m])); }'%m)
for n,mm,ty in(('w','536870914','F'),('ok','2','T')):
    cfd('7646b',ty+'_loop_'+n,'void g(int64* r, int32 m) { int32 i; i = 0; while (i < 1) { i = i + 1; } }\nvoid f(unsigned char* c, int32 m) { g((int64*)c, m); }','void g(int64* r, int32 m) { owns r[0..m]; }\nvoid f(uint8* c, int32 m) { requires m == %s; owns c[0..16]; }'%mm)
    cfd('7646b',ty+'_sh_'+n,'void g(int64* r, int32 m) { return; }\nvoid f(int16* c, int32 m) { g((int64*)c, m); }','void g(int64* r, int32 m) { owns r[0..m]; }\nvoid f(int16* c, int32 m) { requires m == %s; owns c[0..8]; }'%mm)
    cfd('7646b',ty+'_i32_'+n,'void g(int64* r, int32 m) { return; }\nvoid f(int32* c, int32 m) { g((int64*)c, m); }','void g(int64* r, int32 m) { views r[0..m]; }\nvoid f(int32* c, int32 m) { requires m == %s; views c[0..4]; }'%mm)
# 7647
W=9223372036854775808; TY={'int8':(-128,127),'int16':(-2**15,2**15-1),'int32':(-2**31,2**31-1),'int64':(-2**63,2**63-1),'uint8':(0,255),'uint16':(0,65535),'uint32':(0,2**32-1)}
import operator as O
OPS={'<':O.lt,'<=':O.le,'>':O.gt,'>=':O.ge,'==':O.eq,'!=':O.ne}
LIT={'9223372036854775808':W,'-9223372036854775808':-W,'18446744073709551615':2**64-1,'0xFFFFFFFFFFFFFFFF':2**64-1,'(9223372036854775807 + 1)':W,'-(9223372036854775808)':-W,'18446744073709551614 + 1':2**64-1,'9223372036854775809 - 1':W}
def ck(n,ty,v,claim,truth,extra=''):
    cfd('7647',('T_' if truth else 'F_')+n,'%s f(%s x) { return x; }\n%s'%(ty,ty,''),extra+'%s f(%s x) { requires x == %s; ensures %s; }'%(ty,ty,v,claim))
i=0
for t,(lo,hi) in TY.items():
    for v in (-1 if lo<0 else 0, 5, lo if lo> -W else -W+1):
        for ln,(l,lv) in enumerate(LIT.items()):
            for on,(o,f) in enumerate(OPS.items()):
                i+=1
                if (i*7)%11<2: ck('m%s_%d_%d_%d'%(t,abs(v)%1000,ln,on),t,v,'result %s %s'%(o,l),f(v,lv)); 
                if (i*7)%11==3: ck('r%s_%d_%d_%d'%(t,abs(v)%1000,ln,on),t,v,'%s %s result'%(l,o),f(lv,v))
G='-9223372036854775808'; X=lambda n,cl,ex='',v=5,ty='int64': ck(n,ty,v,cl,False,ex); Y=lambda n,cl,ex='',v=5,ty='int64': ck(n,ty,v,cl,True,ex)
X('old','old(x) < '+G); X('at','at(function.entry, x) < '+G); X('add','result + 0 < '+G); X('neg','-result < '+G); X('addl','result < 0 + '+G); X('chain','0 < 1 and result < '+G); X('or','result < %s or result < %s'%(G,G)); X('not','not (result >= %s)'%G); X('impl','result == 5 implies result < '+G); X('fa','forall (k: int64) { k < %s or k == k and k < %s }'%(G,G)); X('ex','exists (k: int64) { k < %s }'%G)
X('pred','low(result)','predicate low(v: int64) { v < %s }\n'%G); X('fn','lowf(result)','function lowf(v: int64) -> bool { v < %s }\n'%G); X('fn2','pick(result) == 1','function pick(v: int64) -> int32 { if v < %s { 1 } else { 0 } }\n'%G); X('if','(if result < %s { 1 } else { 0 }) == 1'%G); X('let','{ let k = %s; result < k }'%G); X('cast','(result as int64) < '+G); X('castu','(result as int32) < '+G); X('min','min(result, 5) < '+G); X('par','(result) < (%s)'%G)
X('c128','(result as int128) < '+G); X('litcast','result < (9223372036854775808 as int64)'); X('lit128','(result as int128) > 18446744073709551615'); X('mix','result - 6 > 9223372036854775807 + 1'); X('sub','result - 9223372036854775808 > 0',v=-1); X('subz','result + 9223372036854775808 < 0',v=5); X('mulz','result * 9223372036854775808 > 0',v=-1); X('eqx','result == 18446744073709551615',v=-1); X('eqx32','result == 18446744073709551615',v=-1,ty='int32'); X('ife','result < (if 0 < 1 { -9223372036854775808 } else { 0 })'); X('ife2','result > (if 0 < 1 { 9223372036854775808 } else { x })',v=-1); X('ife3','(if 0 < 1 { x } else { 0 }) > 9223372036854775808',v=-1); X('ife4','(if 0 < 1 { x } else { 9223372036854775808 }) > 9223372036854775807 + 1',v=-1)
Y('tmin','result > '+G); Y('tge','result >= '+G); Y('tpred','ok(result)','predicate ok(v: int64) { v >= %s }\n'%G); Y('tor','result > %s and result < 9223372036854775808'%G); Y('tne','result != 18446744073709551615',v=-1); Y('tfa','forall (k: int64) { k >= %s }'%G)
for n,v,cl,t in(('u1',W,'result == 9223372036854775808',1),('u2',W+1,'result > 9223372036854775808',1),('u3',5,'result < 9223372036854775808',1),('u4',5,'result > 9223372036854775808',0),('u5',W,'result < 9223372036854775808',0)): ck(n,'uint64','%d'%v,cl,bool(t))
