# call forms: contract over parameters, used with constants at a call
import h,hh,re
CT={'int8':'int8_t','uint8':'uint8_t','int16':'int16_t','uint16':'uint16_t','int32':'int','uint32':'unsigned int','int64':'long long','uint64':'unsigned long long'}
def cl(t,c):
    v=int(re.search(r'-?\d+',c)[0]); s=f'{v}' if v>-2**31 and t[-2:]!='64' and v<2**31 else (f'({v+1}LL - 1)' if v<0 else f'{v}ULL')
    return f'(({CT[t]}){s})'
def progs(pre,P,vs):
    if not all(t in CT for t,_ in vs.values()): return {}
    csig=', '.join(f'{CT[t]} {n}' for n,(t,c) in vs.items()); sig=', '.join(f'{t} {n}' for n,(t,c) in vs.items()); args=', '.join(cl(t,c) for t,c in vs.values())
    eq=''.join(f' requires {n} == {c};' for n,(t,c) in vs.items()); C=f'#include <stdint.h>\nvoid f({csig}) {{ }}\nvoid g(void) {{ f({args}); }}\n'; C1=C.split('void g')[0]; o={}
    C2=f'#include <stdint.h>\nvoid g(void) {{ '+' '.join(f'{CT[t]} {n} = {cl(t,c)};' for n,(t,c) in vs.items())+' }\n'
    H=pre+'\nverifying "a.c";\n'; import a2
    for s,Q in (('+',P),('-',f'not ({P})')):
        q=h.sub(Q,vs)
        o['direct'+s]=H+f'void g() {{ ensures {q}; }}\t'+'void g(void) { }\n'
        o['cvar'+s]=H+f'void f({sig}) {{{eq} ensures {Q}; }}\t'+C1
        o['call'+s]=H+f'void f({sig}) {{{eq} ensures {Q}; }}\nvoid g() {{ ensures {q}; }}\t'+C
        o['req'+s]=H+f'void f({sig}) {{ requires {Q}; }}\nvoid g() {{ }}\t'+C
        o['rq2'+s]=H+f'void f({sig}) {{ requires {Q}; ensures {Q}; }}\nvoid g() {{ ensures {q}; }}\t'+C
    return o
