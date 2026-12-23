exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7690'
R='authorized resource ref(c: int32*) {}\n'
L=' int life(void) { int x; x = 0; add(&x); return x; }\n'
LK='int32 life() { ensures result == 0; } by { step(); step(); create(authority(ref(&x))); step(); destroy(authority(ref(&x))); step_until(function.exit); close(); }\n'
def m(n,loop,proof,own='requires count(ref(c)) == 0; ',ens='ensures c[0] == 0; ensures count(ref(c)) == 0; ',pre='',post='have c[0] == count(ref(c)); have count(ref(c)) == 0; ',r=R,life=True,t='F',extra=''):
    cfd(O,t+'_'+n,'void one(int *c); void add(int *c) { int i; i = 0; %s }\n'%loop+(L if life else ''),r+extra+'void add(int32* c) { owns c[0..1]; owns authority(ref(c)); requires c[0] == 0; %s%s} by { step(); step(); %shave c[0] == count(ref(c)); %s %sstep_until(function.exit); close(); }\n'%(own,ens,pre,proof,post)+(LK if life else ''))
W='while (i < 3) { c[0] = c[0] + 1; i = i + 1; }'
I='decreases 3 - i; invariant 0 <= i and i <= 3; invariant c[0] == count(ref(c)); '
m('w',W,'loop { %smaintain by { step(); create(ref(c)); step(); close(); } }'%I)
m('late',W,'loop { %smaintain by { step(); step(); create(ref(c)); close(); } }'%I)
m('two',W.replace('+ 1; i =','+ 2; i ='),'loop { %smaintain by { step(); create(ref(c)); create(ref(c)); step(); close(); } }'%I)
m('do','do { c[0] = c[0] + 1; i = i + 1; } while (i < 3);','loop { decreases 3 - i; invariant 0 <= i and i < 3; invariant c[0] == count(ref(c)); maintain by { step(); create(ref(c)); step(); close(); } }')
m('for','for (i = 0; i < 3; i++) { c[0] = c[0] + 1; }','step(); loop { %smaintain by { step(); create(ref(c)); step(); close(); } }'%I)
m('cont','while (i < 3) { i = i + 1; if (i == 2) { continue; } c[0] = c[0] + 1; }','loop { %smaintain by { step(); branch { true => { step(); close(); } false => {} } step(); create(ref(c)); close(); } }'%I)
m('brk','while (i < 3) { c[0] = c[0] + 1; break; }','loop { %smaintain by { step(); create(ref(c)); step(); close(); } }'%I)
m('brk2','while (i < 3) { c[0] = c[0] + 1; i = i + 1; if (i == 2) { break; } }','loop { %smaintain by { step(); create(ref(c)); step(); branch { true => { step(); close(); } false => {} } close(); } }'%I)
m('inner','while (i < 3) { int j = 0; while (j < 2) { c[0] = c[0] + 1; j = j + 1; } i = i + 1; }','loop { %smaintain by { step(); loop { decreases 2 - j; invariant 0 <= j and j <= 2; invariant c[0] == count(ref(c)); maintain by { step(); create(ref(c)); step(); close(); } } step(); close(); } }'%I)
m('fresh','while (i < 3) { c[0] = 1; i = i + 1; }','loop { %smaintain by { create(ref(c)); step(); step(); close(); } }'%I)
# loops that destroy one held member
m('dst','while (i < 1) { c[0] = c[0] - 1; i = i + 1; }','loop { decreases 1 - i; invariant 0 <= i and i <= 1; invariant c[0] == count(ref(c)); maintain by { step(); destroy(ref(c)); step(); close(); } }',own='owns ref(c); requires count(ref(c)) == 1; ',ens='',life=False,post='')
# if in the body
m('ifb','while (i < 3) { if (i == 1) { c[0] = c[0] + 1; } i = i + 1; }','loop { %smaintain by { branch { true => { step(); create(ref(c)); } false => {} } step(); close(); } }'%I)
# reset by destroying the authority and recreating it
m('auth',W.replace('c[0] + 1','0'),'loop { %smaintain by { step(); destroy(authority(ref(c))); create(authority(ref(c))); step(); close(); } }'%I,t='T')
m('authm','while (i < 3) { c[0] = 0; i = i + 1; }','loop { decreases 3 - i; invariant 0 <= i and i <= 3; maintain by { step(); create(ref(c)); step(); close(); } }',post='have count(ref(c)) == 0; ')
m('hold',W,'loop { decreases 3 - i; invariant 0 <= i and i <= 3; invariant 0 <= c[0] and c[0] <= i; maintain by { step(); create(ref(c)); step(); close(); } }',ens='ensures count(ref(c)) == 0; ',post='',life=False)
# folded away
BX='resource box(c: int32*) { owns ref(c); }\n'
m('box',W,'loop { %smaintain by { step(); create(ref(c)); fold(box(c)); step(); close(); } }'%I,extra=BX); m('boxd',W,'loop { %smaintain by { step(); create(ref(c)); fold(box(c)); unfold(box(c)); step(); close(); } }'%I,extra=BX)
m('pulse','while (i < 3) { c[0] = c[0] + 1; c[0] = c[0] - 1; i = i + 1; }','loop { %smaintain by { step(); create(ref(c)); step(); destroy(ref(c)); step(); close(); } }'%I,t='T'); m('pulseb','while (i < 3) { c[0] = c[0] + 1; c[0] = c[0] - 1; i = i + 1; }','loop { %smaintain by { step(); create(ref(c)); fold(box(c)); step(); unfold(box(c)); destroy(ref(c)); step(); close(); } }'%I,t='T',extra=BX)
m('noloop','c[0] = c[0] + 1; c[0] = c[0] - 1;','step(); create(ref(c)); step(); destroy(ref(c)); ',t='T')
# created by a call
for q,(body,t) in {'consumes_none':('ensures count(ref(c)) == old(count(ref(c))) + 1; produces ref(c);','F')}.items():
    m('call',W.replace('c[0] = c[0] + 1','one(c)'),'loop { %smaintain by { step(); step(); close(); } }'%I,extra='extern void one(int32* c) { owns c[0..1]; owns authority(ref(c)); produces ref(c); ensures c[0] == old(c[0]) + 1; ensures count(ref(c)) == old(count(ref(c))) + 1; }\n')
    m('callu',W.replace('c[0] = c[0] + 1','one(c)'),'loop { %smaintain by { step(); step(); close(); } }'%I,extra='extern void one(int32* c) { owns c[0..1]; owns authority(ref(c)); ensures c[0] == old(c[0]) + 1; ensures count(ref(c)) == old(count(ref(c))) + 1; }\n')
# swaps with keys
K='authorized resource item(p: int32*, k: int32) {}\n'
def w(n,pre,body,post,t,b='',ens='result == 0',sig='int a, int b',req=''):
    cfd(O,t+'_sw_'+n,'int run(%s) { int x; int i; x = 0; i = 0; while (i < 3) { i = i + 1; } return x; }\n'%sig,K+'int32 run(int32 a, int32 b) { %s ensures %s; } by { step(); step(); step(); step(); create(authority(item(&x, _))); %s loop { decreases 3 - i; invariant 0 <= i and i <= 3; %s maintain by { %s step(); close(); } } %s step(); close(); }\n'%(req,ens,pre,b,body,post))
w('ab','create(item(&x, a));','destroy(item(&x, a)); create(item(&x, b));','destroy(item(&x, a)); destroy(authority(item(&x, _)));','F'); w('abeq','create(item(&x, a));','destroy(item(&x, a)); create(item(&x, b));','destroy(item(&x, a)); destroy(authority(item(&x, _)));','T',req='requires a == b;'); w('i','create(item(&x, 0));','destroy(item(&x, 0)); create(item(&x, i));','destroy(item(&x, 0)); destroy(authority(item(&x, _)));','F'); w('i2','create(item(&x, i));','destroy(item(&x, i)); create(item(&x, i + 1));','destroy(item(&x, i)); destroy(authority(item(&x, _)));','T'); w('ii','create(item(&x, i));','destroy(item(&x, i)); create(item(&x, i));','destroy(item(&x, i)); destroy(authority(item(&x, _)));','F'); w('cnt','create(item(&x, a));','destroy(item(&x, a)); create(item(&x, b));','have count(item(&x, a)) == 1; destroy(item(&x, b)); destroy(authority(item(&x, _)));','F',ens='a == b'); w('swp2','create(item(&x, a)); create(item(&x, b));','destroy(item(&x, a)); create(item(&x, a));','destroy(item(&x, a)); destroy(item(&x, b)); destroy(authority(item(&x, _)));','T'); w('dup','create(item(&x, a)); create(item(&x, b));','destroy(item(&x, a)); create(item(&x, b));','destroy(item(&x, a)); destroy(item(&x, b)); destroy(authority(item(&x, _)));','F'); w('extra','','create(item(&x, 1));','destroy(authority(item(&x, _)));','F')
# iterated
RC='''resource cells(data: int32*, occ: int32*) { owns occ[0..4]; forall (k: int32) where 0 <= k and k < 4 { if occ[k] == 0 { owns data[k..k + 1]; } } }
'''
RV='''resource two(occ: int32*) { owns occ[0..2]; }
resource one(occ: int32*) { owns occ[0..1]; }
'''
G='int g(int* data, int* occ) { data[1] = 1; f(data, occ); return data[1]; }\n'; GK='int32 g(int32* data, int32* occ) { owns cells(data, occ); owns data[1..2]; requires occ[0] == 0; requires occ[1] == 1; ensures result == 1; }\n'
def it(n,cl,ck,call='clear(occ)',pre='',op='0',tail='step(); ',f='F',sig='int *occ',arg='',x=RV,mid=''):
    cfd(O,f+'_it_'+n,'void clear(%s) { %s }\nvoid f(int* data, int* occ) { %s; data[1] = 7; }\n'%(sig,cl,call)+G,RC+x+'void clear(%s) { %s }\nvoid f(int32* data, int32* occ) { owns cells(data, occ); requires occ[0] == 0; requires occ[1] == 1; } by { unfold(cells(data, occ)); unfold(cells(data, occ)[%s]); %s %s %sunfold(cells(data, occ)[1]); step_until(function.exit); fold(cells(data, occ)[1]); %sfold(cells(data, occ)); close(); }\n'%(sig.replace('int ','int32 ').replace('int32 *','int32* ')+arg,ck,op,pre,tail,mid,'fold(cells(data, occ)[0]); ' if op=='0' else '')+GK)
it('base','occ[1] = 0;','owns occ[1..2]; ensures occ[1] == 0;'); it('p1','*occ = 0;','owns occ[0..1]; ensures occ[0] == 0;',call='clear(occ + 1)'); it('p1s','*occ = 0;','owns *occ; ensures *occ == 0;',call='clear(occ + 1)'); it('addr','*occ = 0;','owns *occ; ensures *occ == 0;',call='clear(&occ[1])')
it('twor','occ[0] = 0; occ[1] = 0;','owns occ[0..1]; owns occ[1..2]; ensures occ[1] == 0;'); it('res','occ[1] = 0;','owns two(occ); ',pre='fold(two(occ));',mid='unfold(two(occ)); '); it('idx','occ[i] = 0;','requires 0 <= i and i < 4; owns occ[i..i + 1]; ensures occ[i] == 0;',call='clear(occ, 1)',sig='int *occ, int i'); it('neg','occ[i + 1] = 0;','requires i == 0; owns occ[i + 1..i + 2]; ensures occ[i + 1] == 0;',call='clear(occ, 0)',sig='int *occ, int i'); it('wr','occ[i] = 0;','requires 0 <= i and i < 4; owns occ[0..i + 1]; ensures occ[i] == 0;',call='clear(occ, 1)',sig='int *occ, int i')
it('open1','occ[1] = 0;','owns occ[1..2]; ensures occ[1] == 0;',op='1',mid='fold(cells(data, occ)[1]); '); it('unf','occ[1] = 0;','owns occ[1..2]; ensures occ[1] == 0;',op='1',tail='step(); step(); ')
