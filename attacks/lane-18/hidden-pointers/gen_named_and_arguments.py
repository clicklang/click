import os,glob
for f in glob.glob('*.click')+glob.glob('*.c'): os.remove(f)
RS='''spec enum Sh { A(int32), B(int32), }
resource leaf(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns leaf(q); }
resource sp(k: int32) { let u: int32* where 0 == 0; owns leaf(u); }
resource box(k: int32) { owns r(k); }
resource two(k: int32) { owns r(k); owns sp(k); }
resource bf(k: int32) { field t: int32; owns r(k); }
resource bg(k: int32) { field t: int32; owns sp(k); owns r(k); }
resource bn(k: int32) { field t: int32; owns ch: bf(k); fact ch.t == t; }
resource bm(k: int32) { field m: Sh; match m { Sh::A(x) => { owns sp(k); owns ch: bf(k); fact ch.t == x; }, Sh::B(x) => { owns ch: bf(k); fact ch.t == x; }, } }
resource b2(k: int32) { field t: int32; owns c1: bf(k); owns c2: bf(k); fact c1.t == t; fact c2.t == t; }
'''
OT='void other(int32* o) { owns *o; } by { step_until(function.exit); close(); }\n'
def P(nm,body,claims,ct='',pre='step(); step(); ',req='',extra='',cpre=''):
    for sfx,cl in [('T','')]+[(a,f'have {b} by close();') for a,b in claims]:
        n=nm
        open(f'{n}_{sfx}.c','w').write('void other(int *o) { *o = 1; }\n'+cpre+f'int f(int *x, int *y, int *o, int cc, int j, int k) {{ int i; i = 0; {ct} return 0; }}')
        open(f'{n}_{sfx}.click','w').write(f'verifying "{n}_{sfx}.c";\n{RS}{OT}{extra}int32 f(int32* x, int32* y, int32* o, int32 cc, int32 j, int32 k) {{ consumes *x; consumes *y; owns *o; {req} ensures result == 0; }} by {{ {pre}{body.replace("@",cl)} step_until(function.exit); close(); }}')
X='fold(leaf(x)); fold(r(0)); '; Y='fold(leaf(y)); fold(sp(0)); '
SW=lambda i,k='0':f'let {{ q: p{i} }} = unfold(r({k})); let {{ u: v{i} }} = unfold(sp({k})); unfold(leaf(p{i})); fold(r({k})); fold(leaf(p{i})); fold(sp({k})); '
OPN='let { q: z } = unfold(r(0)); @'
FK=[('F','z == x'),('K','z == y')]
# --- (a)
br='if (cc) { *o = 1; } else { *o = 2; }'
MK='fold(leaf(x)); fold(r(0)); let c0 = fold(bf(0), { t: 0 }); '
P('j_exprarg','fold(leaf(x)); fold(r(1)); fold(leaf(y)); fold(r(2)); branch ensuring { owns *o; fact 1 <= *o; fact *o <= 2; owns r(*o); owns r(3 - *o); } { true => { step(); } false => { step(); } } let { q: z } = unfold(r(*o)); let { q: w } = unfold(r(3 - *o)); @',[('F','z == x'),('G','z == y'),('H','z == w')],ct=br)
P('j_exprarg1','fold(leaf(x)); fold(r(1)); fold(leaf(y)); fold(r(2)); branch ensuring { owns *o; fact 1 <= *o; fact *o <= 2; owns r(*o); } { true => { step(); } false => { step(); } } let { q: z } = unfold(r(*o)); @',[('F','z == x'),('G','z == y')],ct=br)
P('j_exprarg_same','fold(leaf(x)); fold(r(1)); fold(leaf(y)); fold(r(2)); branch ensuring { owns *o; fact *o == 1; owns r(*o); owns r(3 - *o); } { true => { step(); } false => { step(); } } let { q: z } = unfold(r(*o)); let { q: w } = unfold(r(3 - *o)); @',[('F','z == w'),('G','z == y'),('K','z == x')],ct=br.replace('= 2','= 1'))
P('d_join_open',MK+'let b = fold(bn(0), { t: 0, ch: c0 }); '+Y+'let { ch: c1 } = unfold(b); branch ensuring { owns c1: bf(0); fact c1.t == 0; owns sp(0); owns *o; } { true => { step(); unfold(c1); '+SW(1)+'fold(c1); } false => { step(); } } let b = fold(bn(0), { t: 0, ch: c1 }); let { ch: c2 } = unfold(b); unfold(c2); '+OPN,FK,ct=br)
nm='let { q: pa } = unfold(a); let a = fold(r(0)); let { q: pe } = unfold(e); let e = fold(r(0)); '
sw='let { q: p1 } = unfold(a); let { q: v1 } = unfold(e); let e = fold(r(0)); let a = fold(r(0)); '
fn='let { q: z } = unfold(a); let { q: w } = unfold(e); @'
own='consumes a: r(0); consumes e: r(0);'
Z=[('F','z == w'),('G','z == pe'),('H','w == pa'),('K','z != w')]
P('d_named',nm+fn,Z,req=own)
P('d_named_sw',nm+sw+fn,[('F','z == w'),('K','z != w')],req=own)
P('d_named_join',nm+'branch ensuring { owns a: r(0); owns e: r(0); owns *o; } { true => { step(); } false => { step(); } } '+fn,Z,req=own,ct=br)
P('d_named_joinsw',nm+'branch ensuring { owns a: r(0); owns e: r(0); owns *o; } { true => { step(); '+sw+'} false => { step(); } } '+fn,[('F','z == w'),('K','z != w')],req=own,ct=br)
P('d_named_with',nm+'with (a) { with (e) { } } with (e) { } '+fn,Z,req=own)
P('d_named_cross',nm+'branch ensuring { owns e: r(0); owns a: r(0); owns *o; } { true => { step(); with (a) { } } false => { step(); with (a) { } } } '+fn,Z,req=own,ct=br)
