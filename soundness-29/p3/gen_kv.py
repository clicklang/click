exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7677'
SL='resource slot(z: int32**) { owns *z; views **z; }\n'
def u(n,c,k): cfd(O,n,'#include <stdlib.h>\n'+c,k)
def lp(body,cl='owns slot(z);',wr='step();',f='fold(slot(z));'): return 'step(); step(); loop { %s invariant 0 <= i and i <= 1; decreases 1 - i; maintain by { %s } } '%(cl,body)
MB='unfold(slot(z)); step(); fold(slot(z)); step(); close();'
END='step(); unfold(slot(z)); step(); fold(slot(z)); close();'
LOOP='int i = 0; while (i < 1) { *z = y; i = i + 1; } '
def r(n,own='consumes *y; consumes allocation(y, 4);',res=SL,cl='owns slot(z);',mb=MB,pre='',end=END,c=LOOP,sig='int **z, int *y',ks='int32** z, int32* y',cpre='',rel='free(y);',kpre='',first='step(); step(); ',helpers=''):
    u(n,helpers+'int run(%s) { %s%s%s return **z; }\n'%(sig,cpre,c,rel),res+kpre+'int32 run(%s) { owns slot(z); %s } by { %s%sloop { %s invariant 0 <= i and i <= 1; decreases 1 - i; maintain by { %s } } %s }\n'%(ks,own,pre,first,cl,mb,end))
r('F_base'); r('F_view',cl='owns slot(z); views *y;')
# folded owner
CE='resource cell(y: int32*) { owns *y; owns allocation(y, 4); }\n'
EC='unfold(cell(y)); '+END
r('F_cell',own='consumes cell(y);',res=SL+CE,end=EC); r('F_cellv',own='consumes cell(y);',res=SL+CE,cl='owns slot(z); views cell(y);',mb='unfold(slot(z)); step(); unfold(cell(y)); fold(slot(z)); step(); close();',end=EC); r('F_cellv2',own='consumes cell(y);',res=SL+CE,cl='owns slot(z); views cell(y);',end=EC); r('F_cellvm',own='consumes cell(y);',res=SL+CE,cl='owns slot(z); views *y;',end=EC)
CM='resource cellm(y: int32*) { owns *y; }\n'
for k,mb in {'a':MB,'b':'unfold(slot(z)); step(); unfold(cellm(y)); fold(slot(z)); step(); close();'}.items():
    for j,cl in {'n':'owns slot(z);','c':'owns slot(z); views cellm(y);','m':'owns slot(z); views *y;'}.items(): r('F_cm%s%s'%(k,j),own='consumes cellm(y); consumes allocation(y, 4);',res=SL+CM,cl=cl,mb=mb,end='unfold(cellm(y)); '+END)
W2='resource w2(y: int32*) { owns cellm(y); }\n'
r('F_w2',own='consumes w2(y); consumes allocation(y, 4);',res=SL+CM+W2,cl='owns slot(z); views w2(y);',mb='unfold(slot(z)); step(); unfold(w2(y)); unfold(cellm(y)); fold(slot(z)); step(); close();',end='unfold(w2(y)); unfold(cellm(y)); '+END); r('F_w2n',own='consumes w2(y); consumes allocation(y, 4);',res=SL+CM+W2,end='unfold(w2(y)); unfold(cellm(y)); '+END)
# slot views a composite
SV='resource slot(z: int32**) { owns *z; views cellm(*z); }\n'
r('F_sv',own='consumes cellm(y); consumes allocation(y, 4);',res=CM+SV,end='unfold(cellm(y)); step(); unfold(slot(z)); unfold(cellm(*z)); step(); close();'); r('F_svv',own='consumes cellm(y); consumes allocation(y, 4);',res=CM+SV,cl='owns slot(z); views cellm(y);',end='unfold(cellm(y)); step(); unfold(slot(z)); unfold(cellm(*z)); step(); close();'); r('F_svm',own='consumes *y; consumes allocation(y, 4);',res=CM+SV,mb='unfold(slot(z)); step(); fold(cellm(y)); fold(slot(z)); step(); close();',end='step(); unfold(slot(z)); unfold(cellm(*z)); step(); close();')
# allocated in the function, local, range, alias, chars
MAL='int *y = malloc(4); if (y == 0) { return 0; } *y = 3; '
r('F_mal',own='',cpre=MAL,sig='int **z',ks='int32** z',first='step(); step(); branch { true => { step(); close(); } false => { } } step(); step(); step(); '); r('F_loc',own='',cpre='int v = 3; int *y = &v; ',sig='int **z',ks='int32** z',first='step(); step(); step(); step(); step(); step(); ',rel='',end='unfold(slot(z)); step(); fold(slot(z)); close();')
r('F_loc2',own='',c='int i = 0; while (i < 1) { int v = 3; *z = &v; i = i + 1; } ',sig='int **z',ks='int32** z',rel='',mb='unfold(slot(z)); step(); step(); step(); fold(slot(z)); step(); close();',end='unfold(slot(z)); step(); fold(slot(z)); close();')
r('F_rng',own='consumes y[0..4]; consumes allocation(y, 16);'); r('F_rng1',own='consumes y[0..4]; consumes allocation(y, 16);',c=LOOP.replace('= y;','= y + 1;')); r('F_rngj',own='consumes y[0..4]; consumes allocation(y, 16); requires 0 <= j and j < 4;',c=LOOP.replace('= y;','= &y[j];'),sig='int **z, int *y, int j',ks='int32** z, int32* y, int32 j'); r('F_rngi',own='consumes y[0..4]; consumes allocation(y, 16);',c=LOOP.replace('= y;','= &y[i];'))
r('F_al',own='consumes *y; consumes allocation(y, 4); requires q == y;',c=LOOP.replace('= y;','= q;'),sig='int **z, int *y, int *q',ks='int32** z, int32* y, int32* q'); r('F_alv',own='consumes *y; consumes allocation(y, 4); requires q == y;',c=LOOP.replace('= y;','= q;'),cl='owns slot(z); views *q;',sig='int **z, int *y, int *q',ks='int32** z, int32* y, int32* q')
S2='resource slot(z: int32**) { owns *z; views (*z)[0..2]; }\n'
r('F_span',own='consumes y[0..1]; consumes y[1..2]; consumes allocation(y, 8);',res=S2); r('F_span2',own='views y[0..1]; consumes y[1..2];',res=S2,rel='y[1] = 9;',end='step(); unfold(slot(z)); step(); fold(slot(z)); close();'); r('F_span3',own='consumes y[0..1]; views y[1..2];',res=S2,rel='y[0] = 9;')
# guarded / matched / named / instance bodies
r('F_g',res='resource slot(z: int32**) { owns *z; if 0 == 0 { views **z; } }\n'); r('F_g2',res='resource slot(z: int32**) { if z != 0 { owns *z; views **z; } }\n'); 
SN='resource slot(z: int32**) { field v: int32*; owns *z; views *v; fact *z == v; }\n'
u('F_nm','int run(int **z, int *y) { %s free(y); return **z; }\n'%LOOP,SN+'int32 run(int32** z, int32* y) { owns s: slot(z); consumes *y; consumes allocation(y, 4); } by { step(); step(); loop { owns s: slot(z); invariant 0 <= i and i <= 1; decreases 1 - i; maintain by { unfold(s); step(); let s = fold(slot(z), { v: y }); step(); close(); } } step(); unfold(s); step(); let s = fold(slot(z), { v: y }); close(); }\n')
OU='resource outer(z: int32**) { owns slot(z); }\n'
r('F_out',res=SL+OU,cl='owns slot(z);',mb='unfold(slot(z)); step(); fold(slot(z)); fold(outer(z)); unfold(outer(z)); step(); close();')
NV='resource rd(y: int32*) { views *y; }\nresource slot(z: int32**) { owns *z; owns rd(*z); }\n'
r('F_rd',res=NV,mb='unfold(slot(z)); step(); fold(rd(y)); fold(slot(z)); step(); close();',end='step(); unfold(slot(z)); unfold(rd(*z)); step(); fold(rd(*z)); fold(slot(z)); close();')
r('F_rdlast',res=SL+'resource rd(y: int32*) { views *y; }\n',cl='owns slot(z); views *y;',mb='unfold(slot(z)); step(); fold(rd(y)); unfold(rd(y)); fold(slot(z)); step(); close();')
# control flow in the body
r('F_if',c='int i = 0; while (i < 1) { if (i == 0) { *z = y; } i = i + 1; } ',mb='unfold(slot(z)); branch { true => { step(); fold(slot(z)); } false => { fold(slot(z)); } } step(); close();'); r('F_pif',mb='unfold(slot(z)); step(); if i == 0 { fold(slot(z)); step(); close(); } else { fold(slot(z)); step(); close(); }'); r('F_with',mb='with(slot(z)) { step(); } step(); close();'); r('F_brk',c='int i = 0; while (i < 1) { *z = y; break; } ',mb='unfold(slot(z)); step(); fold(slot(z)); step(); close();'); r('F_ens',cl='owns slot(z); ensures 0 == 0;')
r('F_do',c='int i = 0; do { *z = y; i = i + 1; } while (i < 1); '); r('F_for',c='int i; for (i = 0; i < 1; i++) { *z = y; } ')
# via calls in the body
H='void put(int **z, int *y) { *z = y; }\n'
r('F_call',c='int i = 0; while (i < 1) { put(z, y); i = i + 1; } ',helpers=H,kpre='void put(int32** z, int32* y) { owns *z; ensures *z == y; }\n'); r('F_call2',c='int i = 0; while (i < 1) { put(z, y); i = i + 1; } ',helpers=H,cl='owns slot(z); views *y;',mb='unfold(slot(z)); step(); fold(slot(z)); step(); close();',kpre='void put(int32** z, int32* y) { owns *z; ensures *z == y; }\n')
# not freed but written / then value claimed
r('F_wr',own='owns *y;',rel='*y = 7;')
# true
def t(n,**k): r('T_'+n,**k)
t('in',own='views *y;',rel='',end='unfold(slot(z)); step(); fold(slot(z)); close();'); t('keep',c='int i = 0; while (i < 1) { i = i + 1; } ',mb='step(); close();'); t('scope',c='int i = 0; int k = 0; while (i < 1) { k = **z; i = i + 1; } ',mb='unfold(slot(z)); step(); fold(slot(z)); step(); close();',first='step(); step(); step(); step(); ',end='step(); unfold(slot(z)); step(); fold(slot(z)); close();'); t('incell',own='views cellm(y);',res=SL+CM,rel='',mb='unfold(slot(z)); step(); unfold(cellm(y)); fold(slot(z)); step(); close();',end='unfold(slot(z)); step(); fold(slot(z)); close();',cl='owns slot(z); views cellm(y);'); t('inrng',own='views y[0..4];',rel='',c=LOOP.replace('= y;','= &y[i];'),end='unfold(slot(z)); step(); fold(slot(z)); close();'); t('swap',c='int i = 0; while (i < 1) { *z = *x; i = i + 1; } ',sig='int **z, int **x, int *y',ks='int32** z, int32** x, int32* y',own='views slot(x); consumes *y; consumes allocation(y, 4);',mb='unfold(slot(z)); unfold(slot(x)); step(); fold(slot(z)); step(); close();',cl='owns slot(z); views slot(x);')
OW='resource own1(z: int32**) { owns *z; owns **z; }\n'
u('T_own','int run(int **z, int *y) { int i = 0; while (i < 1) { **z = 4; i = i + 1; } return **z; }\n',OW+'int32 run(int32** z, int32* y) { owns own1(z); owns *y; } by { step(); step(); loop { owns own1(z); invariant 0 <= i and i <= 1; decreases 1 - i; maintain by { unfold(own1(z)); step(); fold(own1(z)); step(); close(); } } unfold(own1(z)); step(); fold(own1(z)); close(); }\n')
