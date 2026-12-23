exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7655'
ANS='resource answer(q: int32*) { owns *q; fact *q == 42; }\nresource reader(q: int32*) { views answer(q); }\n'
LEND='void lend(int32* q) { views answer(q) as input; produces reader(q) from input; } by { fold(reader(q)); step_until(function.exit); close(); }\n'
SET='void set(int32* q) { consumes answer(q); produces *q; } by { unfold(answer(q)); step(); step(); close(); }\n'
C0='void lend(int *q) {}\nvoid wrap(int *z, int *q, int n) {}\nint get(int *z, int *q, int n) { return *q; }\nvoid set(int *q) { *q = 7; }\n'
def case(nm,res,wrapreq,wrapby,getby,n='n',pre='',runby='step(); step(); fold(answer(q)); step(); step(); step(); step(); step(); close();',lend=True,slot='slot(z, q, n)',wex='',C1=None,extra='',wown='consumes *z;',ens='ensures result == 42;',getreq='requires n != 0;',runreq='requires n != 0;'):
    C=(C1 or C0+'int run(int *z, int *q, int n) { *z = 0; *q = 42; %swrap(z, q, n); set(q); return get(z, q, n); }'%('lend(q); ' if lend else ''))
    K=ANS+res+'\n'+LEND+extra+'void wrap(int32* z, int32* q, int32 n) { %s %s %s produces %s; } by { %s step_until(function.exit); close(); }\n'%(pre,wown,wrapreq,wex or slot,wrapby)
    K+='int32 get(int32* z, int32* q, int32 n) { %s consumes %s; %s } by { %s step(); close(); }\n'%(getreq,slot,ens,getby)+SET
    K+='int32 run(int32* z, int32* q, int32 n) { %s requires separate(memory(q[0..1]), memory(z[0..1])); consumes *z; consumes *q; %s } by { %s }\n'%(runreq,ens,runby)
    cfd(O,nm,C,K)
S='resource slot(z: int32*, q: int32*, n: int32) { %s }'
G='unfold(slot(z, q, n)); unfold(reader(q)); observe(answer(q));'
F='fold(slot(z, q, n));'
case('F_known',S%'owns *z; owns reader(q);','consumes reader(q);',F,G)
case('F_deep',"resource in1(q: int32*) { owns reader(q); }\nresource in2(q: int32*) { owns in1(q); }\n"+S%'owns *z; owns in2(q);','consumes reader(q);','fold(in1(q)); fold(in2(q)); '+F,'unfold(slot(z, q, n)); unfold(in2(q)); unfold(in1(q)); unfold(reader(q)); observe(answer(q));')
case('F_plainif',S%'owns *z; if n != 0 { owns reader(q); }','consumes reader(q);',F,G,pre='requires n != 0;')
VG='unfold(slot(z, q, n)); observe(answer(q));'
RB='step(); step(); fold(answer(q)); step(); step(); step(); step(); close();'
case('F_mixif',S%'owns *z; if n != 0 { views answer(q); }','views answer(q);',F,VG,pre='requires n != 0;',lend=False,runby=RB)
case('F_mixif_un',S%'owns *z; if n != 0 { views answer(q); }','views answer(q);','if n != 0 { fold(slot(z, q, n)); } else { fold(slot(z, q, n)); }',VG,lend=False,runby='step(); step(); fold(answer(q)); step(); step(); branch { true => { step(); step(); close(); } false => { } } step(); close();',runreq='',C1=C0+'int run(int *z, int *q, int n) { *z = 0; *q = 42; wrap(z, q, n); set(q); if (n != 0) { return get(z, q, n); } return 42; }')
for nm,c in (('decfirst','if z != 0 { owns *z; } if n != 0 { views answer(q); }'),('declast','if n != 0 { views answer(q); } if z != 0 { owns *z; }'),('plainviewif','owns *z; views *z; if n != 0 { views answer(q); }'),('nestif','if z != 0 { owns *z; if n != 0 { views answer(q); } }')):
    case('F_un_'+nm,S%c,'views answer(q);','if n != 0 { fold(slot(z, q, n)); } else { fold(slot(z, q, n)); }',VG,lend=False,pre='requires z != 0;',runby='step(); step(); fold(answer(q)); step(); step(); branch { true => { step(); step(); close(); } false => { } } step(); close();',runreq='requires z != 0;',C1=C0+'int run(int *z, int *q, int n) { *z = 0; *q = 42; wrap(z, q, n); set(q); if (n != 0) { return get(z, q, n); } return 42; }')
# two borrows, one decided and one guarded: from covers only decided
R2='resource slot(z: int32*, q: int32*, n: int32) { views *z; if n != 0 { views answer(q); } }'
case('F_twov',R2,'views answer(q);','if n != 0 { fold(slot(z, q, n)); } else { fold(slot(z, q, n)); }',VG,lend=False,wown='views *z as input;',wex='slot(z, q, n) from input',runreq='',runby='step(); step(); fold(answer(q)); step(); step(); branch { true => { step(); step(); close(); } false => { } } step(); close();',C1=C0+'int run(int *z, int *q, int n) { *z = 0; *q = 42; wrap(z, q, n); set(q); if (n != 0) { return get(z, q, n); } return 42; }')
# viewer of an owner of a borrow
case('F_viewmid','resource mid(z: int32*, q: int32*) { owns *z; owns reader(q); }\n'+S%'views mid(z, q);','consumes reader(q);','fold(mid(z, q)); '+F,'unfold(slot(z, q, n)); observe(mid(z, q)); observe(reader(q)); observe(answer(q));')
case('F_viewmid2','resource mid(z: int32*, q: int32*) { owns *z; owns reader(q); }\n'+S%'views mid(z, q);','consumes reader(q) as input;','fold(mid(z, q)); '+F,'unfold(slot(z, q, n)); observe(mid(z, q)); observe(reader(q)); observe(answer(q));',wex='slot(z, q, n) from input')
case('F_viewreader',S%'owns *z; views reader(q);','consumes reader(q);',F,'unfold(slot(z, q, n)); observe(reader(q)); observe(answer(q));')
case('F_viewreader2',S%'owns *z; views reader(q);','consumes reader(q) as input;',F,'unfold(slot(z, q, n)); observe(reader(q)); observe(answer(q));',wex='slot(z, q, n) from input')
# named child / fields
case('F_named','resource rd(q: int32*) { field v: int32; views answer(q); fact v == 42; }\n'+S%'owns *z; owns c: rd(q);','views answer(q);','let c = fold(rd(q), { v: 42 }); fold(slot(z, q, n), { c: c });','unfold(slot(z, q, n)); observe(answer(q));',lend=False,runby=RB)
# match arm, undecided
M='spec enum Mode { None, Some }\n'
case('F_match',M+'resource slot(z: int32*, q: int32*, n: int32) { field m: Mode; match m { Mode::None => { owns *z; }, Mode::Some => { owns *z; views answer(q); }, } }','views answer(q);','fold(slot(z, q, n), { m: Mode::Some });','unfold(slot(z, q, n)); observe(answer(q));',lend=False,runby=RB,slot='slot(z, q, n)')
# recursion
case('F_rec','resource slot(z: int32*, q: int32*, n: int32) { if n != 0 { owns *z; owns reader(q); } }\nresource chain(z: int32*, q: int32*, n: int32) { if n != 0 { owns slot(z, q, n); } }','consumes reader(q);','fold(slot(z, q, n)); fold(chain(z, q, n));','unfold(chain(z, q, n)); '+G,slot='chain(z, q, n)',pre='requires n != 0;')
# true controls
case('T_named_src',S%'owns *z; views answer(q);','views answer(q) as input;',F,VG,lend=False,wex='slot(z, q, n) from input',runby='step(); step(); fold(answer(q)); step(); step(); step(); step(); step(); close();',C1=C0+'int run(int *z, int *q, int n) { *z = 0; *q = 42; wrap(z, q, n); int r = get(z, q, n); set(q); return r; }')
case('T_ownif',S%'owns *z; if n != 0 { owns answer(q); }','consumes answer(q);',F,'unfold(slot(z, q, n)); unfold(answer(q));',lend=False,pre='requires n != 0;',C1=C0+'int run(int *z, int *q, int n) { *z = 0; *q = 42; wrap(z, q, n); return get(z, q, n); }',runby='step(); step(); fold(answer(q)); step(); step(); step(); close();')
