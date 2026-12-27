"""Correct loops whose body lends, copies or stores a moving piece. Every program is correct (T_)."""
import os,sys
D=sys.argv[1]; os.makedirs(D,exist_ok=True)
CT={'uint8':'unsigned char','int32':'int'}
cnt=0
def emit(n,ty,body,con,pf,ret='return 0;',pre='',ens='0 == 0'):
    global cnt; c=CT[ty]; cnt+=1
    names='upd obs set2 pair cond res box2 rbox'.split()
    C=f'#include <string.h>\nstruct buf {{ {c} *data; int len; }};\nvoid upd({c} *p, int n); int obs(const {c} *p, int n); void ini({c} *p, int n); void pair({c} *a, {c} *b); int cnd({c} *p, int n); void bx({c} *p); void vis(const {c} *a, {c} *b, int n);\n'
    K=f'''verifying "{n}.c";
resource two(p: {ty}*) {{ owns p[0..2]; }}
resource all(p: {ty}*, n: int32) {{ owns p[0..n]; }}
resource hold(b: struct buf*) {{ field data: {ty}*; owns *b; fact b->data == data; fact b->len == 12; owns data[0..12]; }}
extern void upd({ty}* p, int32 n) {{ requires 0 <= n; owns p[0..n]; }}
extern int32 obs(const {ty}* p, int32 n) {{ requires 0 <= n; views p[0..n]; ensures 0 <= result; }}
extern void ini({ty}* p, int32 n) {{ requires 0 <= n; consumes uninitialized(p[0..n]); produces p[0..n]; }}
extern void pair({ty}* a, {ty}* b) {{ owns *a; owns *b; }}
extern int32 cnd({ty}* p, int32 n) {{ requires 0 <= n; owns p[0..n]; ensures result == 0 or result == 1; }}
extern void bx({ty}* p) {{ owns two(p); }}
extern void vis(const {ty}* a, {ty}* b, int32 n) {{ requires 0 <= n; views a[0..n]; owns b[0..n]; }}
'''
    open(f'{D}/T_{n}.c','w').write(C+f'int f({c} *p, {c} *q, struct buf *b, int n, int m, int c) {{ {body} {ret} }}\n')
    open(f'{D}/T_{n}.click','w').write(K.replace(f'"{n}.c"',f'"T_{n}.c"')+f'int32 f({ty}* p, {ty}* q, struct buf* b, int32 n, int32 m, int32 c) {{ {con} ensures {ens}; }} by {{ {pre} {pf} step_until(function.exit); close(); }}\n')
N='requires 0 <= n and n <= 10; '
MAIN=lambda inv,mb,k:'step(); '*k+'step(); step(); loop { decreases 3 - i; invariant 0 <= i and i <= 3; '+inv+(f' maintain by {{ {mb} }}' if mb else '')+' }'
def lp(b,pre='',inc='i = i + 1;'): return f'{pre} int i = 0; while (i < 3) {{ {b} {inc} }}'
for ty in ('uint8','int32'):
    z=1 if ty=='uint8' else 4
    body={ 'upd':'upd(p + %s, 2);','obs':'obs(p + %s, 2);','upd1':'upd(p + %s, 1);','upd3':'upd(p + %s, 3);','pair':'pair(p + %s, p + %s + 1);','cnd':'cnd(p + %s, 2);',
      'updobs':'upd(p + %s, 2); obs(p + %s, 2);','updupd':'upd(p + %s, 2); upd(p + %s, 2);','st2':'p[%s] = 1; p[%s + 1] = 2;','rdst':'p[%s] = p[%s + 1];','updst':'upd(p + %s, 2); p[%s] = 3;','ifupd':'if (c) { upd(p + %s, 2); }','ifelse':'if (c) { upd(p + %s, 2); } else { obs(p + %s, 2); }',
      'set':'memset(p + %s, 0, '+str(2*z)+');','cpy':'memcpy(p + %s, q + %s, '+str(2*z)+');','vis':'vis(q + %s, p + %s, 2);','var':f'{CT[ty]} *e = p + %s; upd(e, 2);','updall':'upd(p, 12); upd(p + %s, 2);','brk':'if (cnd(p + %s, 2)) { break; }','cont':'if (c) { i = i + 1; continue; } upd(p + %s, 2);'}
    for op,b in body.items():
        for off in ('i','n','n + i' ,'i + 1','2 * i','1'):
            k=b.count('%s'); t=b%((off,)*k)
            Q='views q[0..12]; ' if 'q +' in t else ''
            c0='owns p[0..12]; '+Q+('requires 0 <= n and n <= 6; ' if 'n' in off else '')
            fn=f'{ty}_{op}_'+off.replace(' ','').replace('+','p').replace('*','x')
            emit(fn+'_r',ty,lp(t),c0,MAIN('','',0),ret='int r = p[0]; return 0;')
            if off in('i','n'):
                emit(fn+'_o',ty,lp(t),c0,MAIN('owns p[0..12];','',0),ret='int r = p[0]; return 0;')
                emit(fn+'_c',ty,lp(t),c0.replace('owns','consumes'),MAIN('','',0))
                emit(fn+'_b',ty,lp(t,'p[0] = 5;'),c0,MAIN('','',1),ret='upd(p, 12); return 0;')
                emit(fn+'_two',ty,lp(t)+' int j = 0; while (j < 3) { upd(p + j, 2); j = j + 1; }',c0,MAIN('','',0)+' step(); step(); loop { decreases 3 - j; invariant 0 <= j and j <= 3; }')
    # variable limit and step
    emit(f'{ty}_lim',ty,'int i = 0; while (i + 2 <= m) { upd(p + i, 2); i = i + 2; }','owns p[0..m]; requires 0 <= m and m <= 100; ','step(); step(); loop { decreases m - i; invariant 0 <= i and i <= m; }')
    emit(f'{ty}_lim1',ty,'int i = 0; while (i < m - 1) { upd(p + i, 2); i = i + 1; }','owns p[0..m]; requires 1 <= m and m <= 100; ','step(); step(); loop { decreases m - i; invariant 0 <= i and i <= m - 1; }')
    emit(f'{ty}_down',ty,'int i = 10; while (i > 0) { i = i - 1; upd(p + i, 2); }','owns p[0..12]; ','step(); step(); loop { decreases i; invariant 0 <= i and i <= 10; }')
    emit(f'{ty}_len',ty,'int i = 0; while (i < 3) { upd(p + i, m); i = i + 1; }','owns p[0..12]; requires 0 <= m and m <= 9; ',MAIN('','',0))
    emit(f'{ty}_ptr',ty,f'{CT[ty]} *e = p; int i = 0; while (i < 3) {{ upd(e, 2); e = e + 1; i = i + 1; }}','owns p[0..12]; ',MAIN('invariant e == p + i;','',2))
    emit(f'{ty}_for',ty,'for (int i = 0; i < 3; i++) { upd(p + i, 2); }','owns p[0..12]; ',MAIN('','',0))
    emit(f'{ty}_nest',ty,'int i = 0; while (i < 3) { int j = 0; while (j < 2) { upd(p + i + j, 2); j = j + 1; } i = i + 1; }','owns p[0..12]; ',MAIN('','step(); step(); loop { decreases 2 - j; invariant 0 <= j and j <= 2; } step();',0))
    for off in('i','n'):
        c0='owns p[0..12]; '+(N if off=='n' else '')
        emit(f'{ty}_box_{off}',ty,lp(f'bx(p + {off});'),c0,MAIN('',f'fold(two(p + {off})); step(); unfold(two(p + {off})); step();',0))
        emit(f'{ty}_with_{off}',ty,lp(f'upd(p + {off}, 2);'),'owns all(p, 12); '+(N if off=='n' else ''),MAIN('owns all(p, 12);','with (all(p, 12)) { step(); } step();',0))
        emit(f'{ty}_refold_{off}',ty,lp(f'upd(p + {off}, 2);'),'owns all(p, 12); '+(N if off=='n' else ''),MAIN('owns all(p, 12);','unfold(all(p, 12)); step(); fold(all(p, 12)); step();',0))
        emit(f'{ty}_ini_{off}',ty,lp(f'upd(p + {off}, 2);','ini(p, 12);'),'consumes uninitialized(p[0..12]); '+(N if off=='n' else ''),MAIN('','',1),ret='upd(p, 12); return 0;')
        emit(f'{ty}_hold_{off}',ty,lp(f'upd(b->data + {off}, 2);'),'owns h: hold(b); '+(N if off=='n' else ''),MAIN('owns h: hold(b);','with (h) { step(); } step();',0))
        emit(f'{ty}_other_{off}',ty,lp(f'upd(p + {off}, 2);'),'owns p[0..12]; owns q[0..12]; requires q[1] == 7; '+(N if off=='n' else ''),MAIN('','',0),ret='return q[1];',ens='result == 7')
print(cnt)
