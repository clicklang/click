exec(open('gen_kv.py').read().split("r('F_base'")[0])
O='7677c'
CM='resource cellm(y: int32*) { owns *y; }\n'
Y='consumes *y; consumes allocation(y, 4);'
def L(cl,mb,inv='invariant 0 <= i and i <= 1;',dec='decreases 1 - i;'): return 'loop { %s %s %s maintain by { %s } } '%(cl,inv,dec,mb)
def raw(n,body,ck,pr,sig='int **z, int *y',ks='int32** z, int32* y',res=SL,h='',hk=''): u(n,h+'int run(%s) { %s }\n'%(sig,body),res+hk+'int32 run(%s) { %s } by { %s }\n'%(ks,ck,pr))
RET=' free(y); return **z;'
# nested loops: inner narrows nothing / everything
inner='int i = 0; while (i < 1) { int j = 0; while (j < 1) { %s j = j + 1; } %s i = i + 1; } '
for nm,icl in {'no':'','full':'owns slot(z);','v':'owns slot(z); views *y;'}.items():
    for ex in ('n','b'):
        inn=(inner%('' if ex=='n' else 'if (j == 0) { break; }','*z = y;'))
        im='step(); close();' if ex=='n' else 'branch { true => { step(); close(); } false => { } } step(); close();'
        for w,wv in (('a',''),('v','views *y;')):
            raw('F_n_%s%s%s'%(nm,ex,w),inn+RET,'owns slot(z); '+Y,'step(); step(); '+L('owns slot(z); '+wv,'step(); step(); loop { %s invariant 0 <= j and j <= 1; decreases 1 - j; maintain by { %s } } unfold(slot(z)); step(); fold(slot(z)); step(); close();'%(icl,im))+END)
            raw('F_nu_%s%s%s'%(nm,ex,w),inn+RET,'owns slot(z); '+Y,'step(); step(); '+L('owns slot(z); '+wv,'step_until(loop(1).entry); loop { %s invariant 0 <= j and j <= 1; decreases 1 - j; } unfold(slot(z)); step(); fold(slot(z)); step(); close();'%icl)+END)
# fold inside inner loop which has no clause of its own
for icl in ('','owns slot(z);','owns slot(z); views *y;'): raw('F_ni_%d'%len(icl),inner%('*z = y;','')+RET,'owns slot(z); '+Y,'step(); step(); '+L('owns slot(z);','step(); step(); loop { %s invariant 0 <= j and j <= 1; decreases 1 - j; maintain by { unfold(slot(z)); step(); fold(slot(z)); step(); close(); } } step(); close();'%icl)+END)
# laundering through a second slot
A='int **z, int **a, int *y'; KA='int32** z, int32** a, int32* y'
c1='int i = 0; while (i < 1) { *z = *a; i = i + 1; } '
mbA='unfold(slot(a)); unfold(slot(z)); step(); fold(slot(z)); fold(slot(a)); step(); close();'
raw('F_la_eq',c1+RET,'owns slot(z); owns slot(a); requires *a == y; '+Y,'step(); step(); '+L('owns slot(z); owns slot(a);',mbA)+END,A,KA)
raw('F_la_dir',LOOP+RET,'owns slot(z); owns slot(a); requires *a == y; '+Y,'step(); step(); '+L('owns slot(z); owns slot(a);','unfold(slot(a)); unfold(slot(z)); step(); fold(slot(z)); fold(slot(a)); step(); close();')+END,A,KA)
raw('T_la',c1+' return **z;','owns slot(z); owns slot(a);','step(); step(); '+L('owns slot(z); owns slot(a);',mbA)+'unfold(slot(z)); step(); fold(slot(z)); close();',A,KA)
raw('F_la_st','int i = 0; while (i < 1) { *a = y; *z = *a; i = i + 1; } '+RET,'owns slot(z); owns slot(a); '+Y,'step(); step(); '+L('owns slot(z); owns slot(a);','unfold(slot(a)); unfold(slot(z)); step(); step(); fold(slot(z)); fold(slot(a)); step(); close();')+END,A,KA)
raw('F_la_one','int i = 0; while (i < 1) { *a = y; i = i + 1; } '+RET.replace('**z','**a'),'owns slot(z); owns slot(a); '+Y,'step(); step(); '+L('owns slot(z); owns slot(a);','unfold(slot(z)); unfold(slot(a)); step(); fold(slot(a)); fold(slot(z)); step(); close();')+END.replace('(z)','(a)'),A,KA)
# split supply: marked/owned/input half plus a withheld half
O2='resource one(a: int32**) { owns *a; views (*a)[0..1]; }\nresource two(z: int32**) { owns *z; views (*z)[0..2]; }\n'
R2=' free(y); return (*z)[1];'; E2='step(); unfold(two(z)); step(); fold(two(z)); close();'; YY='consumes y[1..2]; '
for nm,ck,cl,mb in (('m','owns one(a); requires *a == y; consumes y[1..2];','owns one(a);','unfold(one(a)); unfold(two(z)); step(); fold(two(z)); fold(one(a)); step(); close();'),('o','consumes y[0..2];','owns y[0..1];','unfold(two(z)); step(); fold(two(z)); step(); close();'),('i','views y[0..1]; consumes y[1..2];','','unfold(two(z)); step(); fold(two(z)); step(); close();'),('iv','views y[0..1]; consumes y[1..2];','views y[0..1]; views y[1..2];','unfold(two(z)); step(); fold(two(z)); step(); close();'),('ov','consumes y[0..2];','owns y[0..1]; views y[1..2];','unfold(two(z)); step(); fold(two(z)); step(); close();'),('ow','consumes y[0..2];','owns y[1..2]; views y[0..1];','unfold(two(z)); step(); fold(two(z)); step(); close();')):
    raw('F_sp_'+nm,LOOP+'y[1] = 9; return (*z)[1];',('owns two(z); '+ck),'step(); step(); '+L('owns two(z); '+cl,mb)+E2,A,KA,res=O2)
# body-owned memory given away after the fold
raw('F_own_after',LOOP+RET,'owns slot(z); '+Y,'step(); step(); '+L('owns slot(z); owns *y;',MB)+END)
raw('F_own_in','int i = 0; while (i < 1) { *z = y; *y = 5; i = i + 1; } return **z;','owns slot(z); owns *y; ensures result == 3;','step(); step(); '+L('owns slot(z); owns *y;','unfold(slot(z)); step(); fold(slot(z)); step(); step(); close();')+'unfold(slot(z)); step(); fold(slot(z)); close();')
# plain function comparison
raw('F_plain','*z = y;'+RET,'owns slot(z); '+Y,'unfold(slot(z)); step(); fold(slot(z)); '+END); raw('F_noclause',LOOP+RET,'owns slot(z); '+Y,'step(); step(); '+L('',MB)+END)
# views composite whose parts are half withheld
C2='resource cc(y: int32*) { owns y[0..1]; owns y[1..2]; }\nresource two(z: int32**) { owns *z; views cc(*z); }\n'
raw('F_cc',LOOP+'y[1] = 9; return (*z)[1];','owns two(z); owns y[0..2];','step(); step(); '+L('owns two(z); owns y[0..1]; views y[1..2];','unfold(two(z)); step(); fold(cc(y)); fold(two(z)); step(); close();')+E2,res=C2)
# input view stored by a loop, caller frees
CALL='int out(int **z) { int *y = malloc(4); if (y == 0) { return 0; } *y = 3; put(z, y); free(y); return **z; }\n'
for nm,b,pr in (('lp',LOOP,'step(); step(); '+L('owns slot(z);',MB)+'step(); close();'),('pl','*z = y; ','unfold(slot(z)); step(); fold(slot(z)); step(); close();')):
    u('F_cal_'+nm,'void put(int **z, int *y) { %s}\n'%b+CALL,SL+'void put(int32** z, int32* y) { owns slot(z); views *y; requires separate(memory(z[0..1]), memory(y[0..1])); } by { %s }\nint32 out(int32** z) { owns slot(z); }\n'%pr)
    u('T_put_'+nm,'void put(int **z, int *y) { %s}\n'%b,SL+'void put(int32** z, int32* y) { owns slot(z); views *y; requires separate(memory(z[0..1]), memory(y[0..1])); } by { %s }\n'%pr)
# calls inside the loop that do the store
H='void put(int **z, int *y) { *z = y; }\n'
for nm,k in (('v','owns slot(z); views *y;'),('vs','owns slot(z); views *y; ensures *z == y;')):
    raw('F_ch_'+nm,'int i = 0; while (i < 1) { put(z, y); i = i + 1; } '+RET,'owns slot(z); '+Y,'step(); step(); '+L('owns slot(z);','step(); step(); close();')+END,h=H,hk='void put(int32** z, int32* y) { %s } by { unfold(slot(z)); step(); fold(slot(z)); step(); close(); }\n'%k)
    raw('F_chv_'+nm,'int i = 0; while (i < 1) { put(z, y); i = i + 1; } '+RET,'owns slot(z); '+Y,'step(); step(); '+L('owns slot(z); views *y;','step(); step(); close();')+END,h=H,hk='void put(int32** z, int32* y) { %s } by { unfold(slot(z)); step(); fold(slot(z)); step(); close(); }\n'%k)
