exec(open('gen_kv.py').read().split("r('F_base'")[0])
O='7677b'
CM='resource cellm(y: int32*) { owns *y; }\nresource w2(y: int32*) { owns cellm(y); }\n'
u2='unfold(w2(y)); unfold(cellm(y)); '
V=dict(own='consumes w2(y); consumes allocation(y, 4);',res=SL+CM,cl='owns slot(z); views w2(y);',mb='unfold(slot(z)); step(); unfold(w2(y)); unfold(cellm(y)); fold(slot(z)); step(); close();',end=u2+END)
# value proof: stale value after free is observed as claimed
u('F_val','int run(int **z, int *y) { *y = 3; int i = 0; while (i < 1) { *z = y; i = i + 1; } *y = 7; return **z; }\n',SL+CM+'int32 run(int32** z, int32* y) { owns slot(z); owns w2(y); ensures result == 3; } by { unfold(w2(y)); unfold(cellm(y)); step(); fold(cellm(y)); fold(w2(y)); step(); step(); loop { owns slot(z); views w2(y); invariant 0 <= i and i <= 1; invariant i == 1 implies **z == 3; decreases 1 - i; maintain by { unfold(slot(z)); step(); unfold(w2(y)); unfold(cellm(y)); fold(slot(z)); step(); close(); } } unfold(w2(y)); unfold(cellm(y)); step(); fold(cellm(y)); fold(w2(y)); unfold(slot(z)); step(); fold(slot(z)); close(); }\n')
r('F_w2m',**{**V,'cl':'owns slot(z); views cellm(y);','mb':'unfold(slot(z)); step(); unfold(cellm(y)); fold(slot(z)); step(); close();'}); r('F_w2y',**{**V,'cl':'owns slot(z); views *y;','mb':MB})
r('F_w2al',**{**V,'own':'consumes w2(y);','res':SL+'resource cellm(y: int32*) { owns *y; owns allocation(y, 4); }\nresource w2(y: int32*) { owns cellm(y); }\n'})
r('F_w3',**{**V,'res':SL+CM+'resource w3(y: int32*) { owns w2(y); }\n','own':'consumes w3(y); consumes allocation(y, 4);','cl':'owns slot(z); views w3(y);','mb':V['mb'].replace('unfold(w2','unfold(w3(y)); unfold(w2'),'end':'unfold(w3(y)); '+V['end']})
r('F_w2with',**{**V,'mb':'with(slot(z)) { step(); unfold(w2(y)); unfold(cellm(y)); } step(); close();'})
r('F_w2if',**{**V,'c':'int i = 0; while (i < 1) { if (i == 0) { *z = y; } i = i + 1; } ','mb':'unfold(slot(z)); branch { true => { step(); unfold(w2(y)); unfold(cellm(y)); fold(slot(z)); } false => { fold(slot(z)); } } step(); close();'})
N='struct nd { struct nd *next; int v; };\n'
SEP='requires separate(memory(z[0..1]), memory(y[0..1])); '
def t(n,**k): r('T_'+n,**k)
t('in',own='views *y; '+SEP,rel='',end='unfold(slot(z)); step(); fold(slot(z)); close();'); t('incell',own='views cellm(y); '+SEP,res=SL+CM,rel='',mb='unfold(slot(z)); step(); unfold(cellm(y)); fold(slot(z)); step(); close();',end='unfold(slot(z)); step(); fold(slot(z)); close();',cl='owns slot(z); views cellm(y);'); t('inw2',**{**V,'own':'views w2(y); '+SEP,'rel':'','end':'unfold(slot(z)); step(); fold(slot(z)); close();'})
t('inrng',own='views y[0..4]; requires separate(memory(z[0..1]), memory(y[0..4]));',rel='',c=LOOP.replace('= y;','= &y[0];'),end='unfold(slot(z)); step(); fold(slot(z)); close();')
t('both',own='views *y; owns *k; requires separate(memory(z[0..1]), memory(k[0..1])); '+SEP,sig='int **z, int *y, int *k',ks='int32** z, int32* y, int32* k',rel='*k = 3;',end='step(); unfold(slot(z)); step(); fold(slot(z)); close();')
# release before loop, body views a copy; view of a different owned object read only (no store)
t('rd',own='consumes *y; consumes allocation(y, 4);',c='int i = 0; int k = 0; while (i < 1) { k = *y; i = i + 1; } ',first='step(); step(); step(); step(); ',cl='owns slot(z); views *y;',mb='step(); step(); close();')
RD='resource rd(y: int32*) { views *y; }\n'
t('tmp',own='consumes *y; consumes allocation(y, 4);',res=SL+RD,c='int i = 0; int k = 0; while (i < 1) { k = *y; i = i + 1; } ',first='step(); step(); step(); step(); ',cl='owns slot(z); views *y;',mb='fold(rd(y)); unfold(rd(y)); step(); step(); close();')
t('tmpcall',own='consumes *y; consumes allocation(y, 4);',res=SL+RD,c='int i = 0; int k = 0; while (i < 1) { k = get(y); i = i + 1; } ',first='step(); step(); step(); step(); ',cl='owns slot(z); views *y;',mb='fold(rd(y)); step(); unfold(rd(y)); step(); close();',helpers='int get(int *y) { return *y; }\n',kpre='int32 get(int32* y) { owns rd(y); } by { unfold(rd(y)); step(); fold(rd(y)); close(); }\n')
